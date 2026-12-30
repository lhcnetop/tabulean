#include <lean/lean.h>
static inline double bits_of(uint64_t u){double d;__builtin_memcpy(&d,&u,8);return d;}
static inline uint64_t bits_to(double d){uint64_t u;__builtin_memcpy(&u,&d,8);return __builtin_isnan(d)?0x7ff8000000000000ull:u;}
#define lean_float_of_bits bits_of
#define lean_float_to_bits bits_to
