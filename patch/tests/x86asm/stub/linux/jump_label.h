struct x86_key { int on; };
#define DEFINE_STATIC_KEY_FALSE(k) struct x86_key k
#define static_branch_likely(k) ((k)->on)
#define static_branch_enable(k) ((k)->on = 1)
