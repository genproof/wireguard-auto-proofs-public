#include "quickproof_kernel.h"
typedef unsigned __int128 u128;
static inline u64 get_unaligned_le64(const void *p){ const u8 *b=p; u64 v=0; for(int i=7;i>=0;i--) v=(v<<8)|b[i]; return v; }
