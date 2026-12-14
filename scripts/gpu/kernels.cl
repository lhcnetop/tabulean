// Kernels do estudo de GPU. Constantes RB (bits por dígito), WG (itens por grupo) e KPI
// (chaves por item) vêm de quem compila.
#define R (1u << RB)
#define TILE (WG * KPI)

// ---- Redução: cada item soma posições espaçadas; o grupo junta; a CPU soma um valor por grupo ----
#define REDUZ(NOME, T, ZERO, OP)                                                                   \
kernel void NOME(global const T* a, global T* out, uint n, local T* t) {                           \
  const uint g = get_global_id(0), gs = get_global_size(0), l = get_local_id(0);                   \
  T s = ZERO;                                                                                      \
  for (uint i = g; i < n; i += gs) s = OP(s, a[i]);                                                \
  t[l] = s; barrier(CLK_LOCAL_MEM_FENCE);                                                          \
  for (uint d = get_local_size(0) / 2; d > 0; d /= 2) {                                            \
    if (l < d) t[l] = OP(t[l], t[l + d]);                                                          \
    barrier(CLK_LOCAL_MEM_FENCE); }                                                                \
  if (l == 0) out[get_group_id(0)] = t[0];                                                         \
}
#define MAIS(x, y) ((x) + (y))
REDUZ(soma_i64, long, 0, MAIS)
REDUZ(soma_f64, double, 0.0, MAIS)
REDUZ(min_u64, ulong, ULONG_MAX, min)
REDUZ(max_u64, ulong, 0, max)

// ---- Expressão: a - b * 0.5 ----
kernel void expr(global const double* a, global const double* b, global double* o) {
  uint i = get_global_id(0); o[i] = a[i] - b[i] * 0.5;
}

// ---- Escolha de linhas ----
kernel void gather(global const ulong* a, global const uint* p, global ulong* o) {
  uint i = get_global_id(0); o[i] = a[p[i]];
}

// ---- Radix LSD estável: contar, somar prefixos, espalhar ----
kernel void prepara(global const ulong* a, global ulong* k, global uint* ix, ulong flip, uint real) {
  uint i = get_global_id(0); ulong b = a[i];
  if (real) {   // float64: a mesma normalização de `DType.keyF64`
    if (b == 0x8000000000000000UL) b = 0;
    else if ((b & 0x7FFFFFFFFFFFFFFFUL) > 0x7FF0000000000000UL) b = 0x7FF8000000000000UL;
    b = (b >> 63) ? ~b : (b | 0x8000000000000000UL);
  } else b ^= 0x8000000000000000UL;
  k[i] = b ^ flip; ix[i] = i;
}

kernel void conta(global const ulong* k, global uint* cnt, uint n, uint tiles, ulong mn, uint sh, local uint* h) {
  const uint l = get_local_id(0), t = get_group_id(0);
  for (uint d = l; d < R; d += WG) h[d] = 0;
  barrier(CLK_LOCAL_MEM_FENCE);
  const uint lo = t * TILE + l * KPI, hi = min(lo + KPI, n);
  for (uint i = lo; i < hi; i++) atomic_inc(&h[(uint)((k[i] - mn) >> sh) & (R - 1)]);
  barrier(CLK_LOCAL_MEM_FENCE);
  for (uint d = l; d < R; d += WG) cnt[d * tiles + t] = h[d];
}

#define BLK 512u
kernel void pre1(global const uint* c, global uint* s, uint m) {
  uint g = get_global_id(0), a = 0;
  for (uint i = g * BLK; i < min((g + 1) * BLK, m); i++) a += c[i];
  s[g] = a;
}
kernel void pre2(global uint* s, uint m) {   // um item só: m é pequeno
  uint a = 0; for (uint i = 0; i < m; i++) { uint x = s[i]; s[i] = a; a += x; }
}
kernel void pre3(global uint* c, global const uint* s, uint m) {
  uint g = get_global_id(0), a = s[g];
  for (uint i = g * BLK; i < min((g + 1) * BLK, m); i++) { uint x = c[i]; c[i] = a; a += x; }
}

kernel void espalha(global const ulong* k, global const uint* ix, global ulong* k2, global uint* ix2,
                    global const uint* cnt, uint n, uint tiles, ulong mn, uint sh, local ushort* h, local uint* b) {
  const uint l = get_local_id(0), t = get_group_id(0);
  local ushort* me = h + l * R;
  for (uint d = 0; d < R; d++) me[d] = 0;
  const uint lo = t * TILE + l * KPI, hi = min(lo + KPI, n);
  for (uint i = lo; i < hi; i++) me[(uint)((k[i] - mn) >> sh) & (R - 1)]++;
  barrier(CLK_LOCAL_MEM_FENCE);
  for (uint d = l; d < R; d += WG) {
    b[d] = cnt[d * tiles + t];
    ushort a = 0;
    for (uint i = 0; i < WG; i++) { ushort x = h[i * R + d]; h[i * R + d] = a; a += x; }
  }
  barrier(CLK_LOCAL_MEM_FENCE);
  for (uint i = lo; i < hi; i++) {
    ulong x = k[i]; uint d = (uint)((x - mn) >> sh) & (R - 1);
    uint p = b[d] + me[d]++;
    k2[p] = x; ix2[p] = ix[i];
  }
}

// ---- Join: primeira posição de `o` (linhas da direita em ordem de chave) com chave >= a da esquerda ----
kernel void busca(global const ulong* kl, global const ulong* kr, global uint* pos, uint m) {
  uint i = get_global_id(0), lo = 0, hi = m; ulong k = kl[i];
  while (lo < hi) { uint c = (lo + hi) / 2; if (kr[c] < k) lo = c + 1; else hi = c; }
  pos[i] = lo;
}
