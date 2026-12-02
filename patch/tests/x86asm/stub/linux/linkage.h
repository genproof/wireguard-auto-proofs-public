/* the assembler side of the kernel's linkage.h */
#define SYM_FUNC_START(n) .globl n; .type n, @function; n:
#define SYM_TYPED_FUNC_START(n) SYM_FUNC_START(n)
#define SYM_FUNC_START_LOCAL(n) .type n, @function; n:
#define SYM_FUNC_END(n) .size n, . - n
#define RET ret
