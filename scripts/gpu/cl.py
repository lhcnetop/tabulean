"""Acesso mínimo ao OpenCL do driver, só com ctypes: nada para instalar.

Usa `OpenCL.dll`, que já vem com o driver de vídeo; o kernel é compilado pelo próprio driver."""
import ctypes as C

cl = C.WinDLL("OpenCL.dll")
P, U, Z, UL, I = C.c_void_p, C.c_uint, C.c_size_t, C.c_uint64, C.c_int


def _f(nome, res, *args):
    f = getattr(cl, nome)
    f.restype, f.argtypes = res, args
    return f


_plat = _f("clGetPlatformIDs", I, U, P, P)
_dev = _f("clGetDeviceIDs", I, P, UL, U, P, P)
_info = _f("clGetDeviceInfo", I, P, U, Z, P, P)
_ctx = _f("clCreateContext", P, P, U, P, P, P, P)
_queue = _f("clCreateCommandQueue", P, P, P, UL, P)
_buf = _f("clCreateBuffer", P, P, UL, Z, P, P)
_rel = _f("clReleaseMemObject", I, P)
_prog = _f("clCreateProgramWithSource", P, P, U, P, P, P)
_build = _f("clBuildProgram", I, P, U, P, C.c_char_p, P, P)
_log = _f("clGetProgramBuildInfo", I, P, P, U, Z, P, P)
_kern = _f("clCreateKernel", P, P, C.c_char_p, P)
_arg = _f("clSetKernelArg", I, P, U, Z, P)
_run = _f("clEnqueueNDRangeKernel", I, P, P, U, P, P, P, U, P, P)
_wr = _f("clEnqueueWriteBuffer", I, P, P, U, Z, Z, P, U, P, P)
_rd = _f("clEnqueueReadBuffer", I, P, P, U, Z, Z, P, U, P, P)
_map = _f("clEnqueueMapBuffer", P, P, P, U, UL, Z, Z, U, P, P, P)
_finish = _f("clFinish", I, P)


def ok(e):
    if e != 0:
        raise RuntimeError(f"OpenCL: erro {e}")


class Local:
    def __init__(self, bytes_):
        self.n = bytes_


class Gpu:
    def __init__(self):
        e = I()
        np_ = U()
        ok(_plat(0, None, C.byref(np_)))
        ps = (P * np_.value)()
        ok(_plat(np_.value, ps, None))
        self.dev = None
        for p in ps:
            d = P()
            if _dev(p, 4, 1, C.byref(d), None) == 0:   # 4 = CL_DEVICE_TYPE_GPU
                nome = self._str(d, 0x102B)
                if self.dev is None or "NVIDIA" in nome:
                    self.dev, self.nome = d, nome
        ds = (P * 1)(self.dev)
        self.ctx = P(_ctx(None, 1, ds, None, None, C.byref(e))); ok(e.value)
        self.q = P(_queue(self.ctx, self.dev, 0, C.byref(e))); ok(e.value)
        self.ds = ds

    def _str(self, d, k):
        b = C.create_string_buffer(65536)
        ok(_info(d, k, 65536, b, None))
        return b.value.decode()

    def resumo(self):
        def u(k, t=UL):
            x = t(); ok(_info(self.dev, k, C.sizeof(t), C.byref(x), None)); return x.value
        return dict(nome=self.nome, driver=self._str(self.dev, 0x102D), versao=self._str(self.dev, 0x102F),
                    unidades=u(0x1002, U), memoria=u(0x101F), alocacao_maxima=u(0x1010), local=u(0x1023),
                    grupo_max=u(0x1004, Z), extensoes=self._str(self.dev, 0x1030))

    def buf(self, n, flags=1):
        e = I(); b = P(_buf(self.ctx, flags, n, None, C.byref(e))); ok(e.value); return b

    def free(self, *bs):
        for b in bs: ok(_rel(b))

    def pinned(self, n):
        """Memória presa do driver, já mapeada: (buffer, endereço)."""
        b = self.buf(n, 1 | (1 << 4))   # CL_MEM_ALLOC_HOST_PTR
        e = I(); p = _map(self.q, b, 1, 3, 0, n, 0, None, None, C.byref(e)); ok(e.value)
        return b, p

    def write(self, b, ptr, n, block=True):
        ok(_wr(self.q, b, int(block), 0, n, ptr, 0, None, None))

    def read(self, b, ptr, n, block=True):
        ok(_rd(self.q, b, int(block), 0, n, ptr, 0, None, None))

    def finish(self):
        ok(_finish(self.q))

    def program(self, src, opts=""):
        e = I(); s = C.c_char_p(src.encode())
        p = P(_prog(self.ctx, 1, C.byref(s), None, C.byref(e))); ok(e.value)
        if _build(p, 1, self.ds, opts.encode(), None, None) != 0:
            b = C.create_string_buffer(200000); _log(p, self.dev, 0x1183, 200000, b, None)
            raise RuntimeError(b.value.decode(errors="replace"))
        return p

    def kernel(self, prog, nome):
        e = I(); k = P(_kern(prog, nome.encode(), C.byref(e))); ok(e.value)

        def call(glob, loc, *args):
            for i, a in enumerate(args):
                if isinstance(a, Local): ok(_arg(k, i, a.n, None))
                elif isinstance(a, P): ok(_arg(k, i, 8, C.byref(a)))
                elif isinstance(a, tuple): x = a[0](a[1]); ok(_arg(k, i, C.sizeof(x), C.byref(x)))
                else: x = U(a); ok(_arg(k, i, 4, C.byref(x)))
            g = (Z * 1)(glob); l = (Z * 1)(loc) if loc else None
            ok(_run(self.q, k, 1, None, g, l, 0, None, None))
        return call
