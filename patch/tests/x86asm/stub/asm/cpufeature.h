/* which instructions the kernel's dispatch may use: set by the test, per run */
extern int x86_level;
#define X86_FEATURE_SSSE3 1
#define X86_FEATURE_AVX 1
#define X86_FEATURE_AVX2 2
#define X86_FEATURE_BMI2 1
#define X86_FEATURE_ADX 1
#define X86_FEATURE_AVX512F 3
#define X86_FEATURE_AVX512VL 3
#define X86_FEATURE_AVX512BW 3
#define boot_cpu_has(f) (x86_level >= (f))
