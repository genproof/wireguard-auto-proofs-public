#define kernel_fpu_begin() do { } while (0)
#define kernel_fpu_end() do { } while (0)
#define XFEATURE_MASK_SSE 1
#define XFEATURE_MASK_YMM 2
#define XFEATURE_MASK_AVX512 4
#define cpu_has_xfeatures(m, n) 1
