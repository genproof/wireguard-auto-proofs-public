/* what the kernel's x86 crypto headers take from the kernel and the shim has no need of */
#define asmlinkage
#define __ro_after_init
#define __aligned(x) __attribute__((aligned(x)))
#define __packed __attribute__((packed))
#define __force
#include <asm/cpufeature.h>
#define __init
#define __exit
#define subsys_initcall(f) extern int x86_unused_##f
#define module_init(f) extern int x86_unused_##f
#define module_exit(f) extern int x86_unused_##f
#define arch_initcall(f) extern int x86_unused_##f
#include <asm/fpu/api.h>
#define round_up(x, y) ((((x) - 1) | ((__typeof__(x))((y) - 1))) + 1)
#define BUILD_BUG_ON(c) _Static_assert(!(c), #c)
#define irq_fpu_usable() 1
