/* the tables' siphash keys: a stream of their own, so that the driver's draws stay aligned with the other side */
#include <stddef.h>
void k_table_random(void *b, size_t n) { for (size_t i = 0; i < n; i++) ((unsigned char *)b)[i] = (unsigned char)(i * 37 + 1); }
