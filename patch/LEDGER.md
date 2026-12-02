# Ledger of the patches

C1 is the code under test as Linux 551c722f has it, built with the flags of `quickproof.conf`. C2 is C1 with Patch 1, which makes it VST-compatible and must not change behaviour. C3 is C2 with Patch 2, what proving the specs needs. C3 is the code the theorems are about. This ledger was written before the proof: nothing in it is checked by Coq, and the proof of the specs on C3 is the rest of this repository.

Verdicts: `identical machine code`, `equivalent` (argument and test), `DIFFERENT`, `not established`. Identical machine code settles a function for that compiler and configuration only, so a row names them.

## Evidence

`patch/tests/stage.sh` takes C2 from a git ref. This repository has no ref for C2: set `C2_REF` to a commit with Patch 1 alone to
rerun the C1-against-C2 comparisons.

On C2 and C3, before the proof.

| key | what ran | result |
|---|---|---|
| reproduce | `patch/check.sh` on C2 and on C3 | byte for byte upstream plus `patch/wgpatch.py` |
| clightgen | all 15 library units of C2, all 54 units of C3 | accepted |
| Clight check | the framework's check for what VST cannot prove | 0 blockers: over all 184 library functions of C2, and in the cone of each of the 39 specs and over every library function on C3 |
| machine code | `patch/tests/machinecode.py trees`, C1 against C2 | clang 23.1.4 `-O3` 84 of 88 functions identical, with and without the kernel flags; `-O2` with them 83 of 87. Only `blake2s_compress_generic`, `blake2s_final`, `curve25519_generic` and `wg_noise_handshake_create_initiation` differ, by P11 to P13, P21 and P02. gcc 15.2 `-O3` 71 of 86: it lays out the rewritten control flow differently |
| native specs | all 39 harnesses on C3, 1,000 seeds, gcc `-O0` with ASan and UBSan, and ccomp | 39 of 39 pass on both |
| interpreter | CompCert's reference interpreter on C3, where a stuck state is undefined behaviour in the semantics of the theorems | no stuck state in any of the 39 harnesses: 19 ran 10 seeds, the 20 heavy ones 1 seed each with a long limit. `patch/tests/interpcheck.c`, which reaches the scatterlist AEAD and port, overlapping xor, a warning, `kfree_sensitive` and the last `wg_peer_put`, ran clean too |
| clean clone | fresh clones of the three stages, without `$LINUX` | `patch/check.sh` passes on C2 and C3; every script in the table ran from a clone of C3 with this machinery, with short runs of the fuzz lanes and a few mutants, and KUnit |
| targets | `machinecode.py targets`, clang `-O3` with the kernel flags, compiled only | identical of 58: i386 45, armv7 48, aarch64 51, powerpc64 big endian 47, mips big endian 45 |
| alive | Alive2 on the hunks' own text | 2 of 2 for P11 and P12, 33 of 33 for P13, 5 of 5 for P21 |
| fixcheck | P22 and P23 at their triggers, call by call | P22: 8,056 cases below the trigger, on all 16 buffered states, calls and buffer as C1; 5,768 at it, all different. P23: 511 below, 353 at it. Three controls with a wrong trigger seen |
| 4 GiB specs | 15 scripted inputs to the specs that take lengths, gcc `-O2`, on C3 and on C3 with P22 and P23 reversed out | all 15 pass on C3; 11 fail without the fixes, on the 8 specs listed below |
| zeroize | gcc and clang `-O3`, with and without the kernel flags, and ccomp | 0 copies of the scalar on the stack, the keypair zeroed before the free. Without the barrier gcc `-O3` leaves 1 copy. In `curve25519_generic` gcc emits 86 zeroing instructions and vector stores with the barrier and 44 without. In the Clight `memzero_explicit` is `memset` then `nondet_bytes(s, 0)` |
| big | `patch/tests/big.sh all`, 22 lines of output per stage, gcc `-O2`, 4 GiB buffers | C3: all cases give the RFC 8439 result. C1 fails the cases of 2^32 bytes and more, and C2 prints what C1 prints on every case, the same crashes included |
| limitscheck, macrocheck | the 13 constants; `UINT_MAX` and the expressions of the fixes | same value and type; 1,000,551 values of `nbytes` |
| directcheck | overlap, flood, edge, variants, direct | kernel and shim agree on 26 overlaps; gcc and ccomp on 24 operand pairs; hacl64 and fiat32 on 300,000 cases, donna64 and donna32 on 2,000,000; `blake2s_final` on 5,000,000, `curve25519_generic` on 400,000: 0 differ |
| x86asm | upstream's assembly and dispatch against the generic C | 1,000,000 iterations at each of three levels, 10,000 curve pairs each: 0 differ. The control of wrong assembly differs at each level, but changes ssse3 and avx2 together, so it does not separate those two. AVX-512 not run: this CPU has none |
| sgcheck | the kernel's text against the port | 300,000 scripts, 11,297,922 values, 3,796 warnings counted alike: they agree; both controls seen |
| kunit | `patch/tests/kunit_uml.sh`, the kernel's KUnit suites of BLAKE2s, ChaCha20-Poly1305, Curve25519 and Poly1305 and WireGuard's three self-tests, inside User-Mode Linux with donna32 and fiat32 forced, C1 against C2 and C1 against C3 | same results, all pass. Both kernels end with the same abort at shutdown. Objects of the clang build, C1 against C2: 75 of 81 functions identical; the 6 that differ are `blake2s_compress_generic`, `blake2s_final`, `chacha_block_generic`, `hchacha_block_generic`, `curve25519_generic`, and `chacha20poly1305_crypt_sg_inplace`, whose text the patch does not touch: it differs by the line number of a `WARN_ON` |
| diff | `patch/diff.sh 100000 3` | C1, C2, C3 and the two small-limit copies: outputs identical on all seeds, and the two wrong copies differ |
| shimtest, refcount_check, refkat, enumcheck, extract_check | | pass; `refcount_check` 4,503,408 operations, 0 differences. `keypairs_sat.sh` was not run: it takes hours per seed |

## Patch 1, hunk by hunk

The 43 hunks of `diff -u` from C1 to C2, in file order. `@@` is the line in C1.

| file | `@@` | id | what | verdict | evidence |
|---|---|---|---|---|---|
| messages.h | 22 | P18 | `enum limits` to macros | equivalent | limitscheck: value and type of each of the 13; directcheck (flood) |
| noise.c | 359 | P01 | `kdf`: `goto out` to nested `if` | identical machine code | clang, kernel, targets; gcc lays it out differently; fuzz (all shapes of `kdf`) |
| noise.c | 509 | P02 | `tai64n_now`: stores through casts to byte stores of the same 12 bytes, also on a misaligned buffer | equivalent | clang differs only as byte stores differ from a word store; fuzz; mutants P02a, P02b |
| noise.c | 529 | P03 | `create_initiation`: `do {`, no identity | identical machine code | kernel; fuzz |
| noise.c | 541 | P03 | `curve25519_generate_public` failing | identical machine code | as above; no input reaches it, injected failure does |
| noise.c | 549 | P03 | `es` failing | identical machine code | as above; fuzz |
| noise.c | 559 | P03 | `ss` failing | identical machine code | as above; fuzz |
| noise.c | 573 | P03 | label `out` | identical machine code | as above; fuzz |
| noise.c | 596 | P04 | `consume_initiation`: `do {`, no identity | identical machine code | clang, kernel, targets; fuzz |
| noise.c | 606 | P04 | `es`, `s`, lookup, `ss`, `{t}` failing | identical machine code | as above; fuzz, every `break` reached |
| noise.c | 637 | P04 | replay or flood | identical machine code | as above; fuzz; mutants P04a, P04b |
| noise.c | 654 | P04 | label `out` | identical machine code | as above |
| noise.c | 678 | P05 | `create_response`: `do {`, wrong state | identical machine code | clang, kernel, targets; fuzz |
| noise.c | 688 | P05 | `curve25519_generate_public` failing | identical machine code | as above; injected failure |
| noise.c | 696 | P05 | `ee`, `se` failing | identical machine code | as above; injected failure for `se` |
| noise.c | 717 | P05 | label `out` | identical machine code | as above |
| noise.c | 738 | P06 | `consume_response`: flag, outer `do {` | identical machine code | clang, kernel, targets fuzz |
| noise.c | 760 | P06 | inner `do {`, `ee`, `se` failing | identical machine code | as above; injected failure for `se` |
| noise.c | 780 | P06 | `{}` failing | identical machine code | as above; fuzz |
| noise.c | 789 | P06 | the state changed under the lock | identical machine code | as above; injected: the state is changed from inside `curve25519` |
| noise.c | 798 | P06 | `fail:` and `out:` | identical machine code | as above; mutants P06a, P06b |
| noise.c | 820 | P07 | `begin_session`: `do {`, wrong state, allocation failure | identical machine code | clang, kernel, targets; fuzz with an injected failure at the one allocation call |
| noise.c | 855 | P07 | label `out` | identical machine code | as above |
| cookie.c | 126 | P08 | `validate_packet`: four verdicts | identical machine code | clang, kernel, targets; fuzz, all four verdicts |
| cookie.c | 208 | P09 | `message_consume`: `do {`, no mac1 sent | identical machine code | clang, kernel, targets; fuzz |
| cookie.c | 231 | P09 | label `out` | identical machine code | as above |
| counter_validate.c | 24 | P10 | `do {`, both rejections | identical machine code | clang, targets; gcc differs by two instructions of layout; fuzz (around both limits), mutants P10a, P10b; kernel's `selftest/counter.c` runs on receive.c's text, not on this copy |
| counter_validate.c | 50 | P10 | label `out` | identical machine code | as above |
| internal/poly1305.h | 7 | P20 | `#include <linux/string.h>`  | identical machine code | no code |
| internal/poly1305.h | 21 | P20 | `poly1305_core_init`: `memset` | identical machine code | clang (`poly1305_init`), kernel; fuzz with a canary-filled context |
| blake2s.c | 14 | P11 | `#include <linux/unaligned.h>`  | identical machine code | no code |
| blake2s.c | 49 | P11, P12 | loads and word copies | equivalent | alive on the hunk's text: syntactically equal for aligned and unaligned data; the whole function differs in clang and gcc; fuzz; kunit; mutants P11a, P12a |
| blake2s.c | 135 | P13 | `blake2s_final`: the first `outlen` bytes of the words, little endian; above 32 it reads on into the context, as `memcpy` does | equivalent | alive on the hunk's text, each `outlen` from 0 to 32; fuzz; mutants P13a, P13b |
| chacha20poly1305.c | 58 | P17 | `__chacha20poly1305_encrypt`: union to struct | identical machine code | clang -O2 and -O3, with and without the kernel flags; gcc lays it out differently; `sizeof(b)` 32 in both; fuzz; kunit |
| chacha20poly1305.c | 76 | P17 | the lengths through `put_unaligned_le64` | identical machine code | clang -O2 and -O3, with and without the kernel flags; gcc lays it out differently; mutant P17a; fuzz; kunit |
| chacha20poly1305.c | 93 | P16 | `chacha20poly1305_encrypt`: `iv` | identical machine code | clang; `memzero_explicit` of `iv` keeps its 16 bytes; fuzz; mutant P16a |
| chacha20poly1305.c | 131 | P17 | `__chacha20poly1305_decrypt`: union to struct | identical machine code | clang -O2 and -O3, with and without the kernel flags; gcc lays it out differently; the output untouched on rejection, with a canary; fuzz; kunit |
| chacha20poly1305.c | 152 | P17 | lengths, mac, compare | identical machine code | clang -O2 and -O3, with and without the kernel flags; gcc lays it out differently; mutants P17b, P17c; fuzz; kunit |
| chacha20poly1305.c | 174 | P16 | `chacha20poly1305_decrypt`: `iv` | identical machine code | clang; fuzz; mutant P16b |
| chacha-block-generic.c | 77 | P14 | `chacha_block_generic`: word copy | identical machine code | clang; gcc and kernel-header builds differ in vectorisation; fuzz; mutant P14a |
| chacha-block-generic.c | 106 | P15 | `hchacha_block_generic` | identical machine code | clang; gcc and kernel-header builds differ in vectorisation; fuzz, 12 and 20 rounds; mutant P15a |
| curve25519-fiat32.c | 202 | P21 | limb loops | equivalent | alive on the helpers in the shapes of their five call sites (distinct locals, and `h == f`): syntactically equal, 5 of 5; `curve25519_generic` differs in all compilers (scheduling); forward copy equals `memmove` for the same or a disjoint object, the only cases; fuzz (low-order, non-canonical, high-bit points); kunit; mutants P21a, P21b |
| poly1305.c | 78 | P19 | `poly1305_final`: `memset` | identical machine code | clang, kernel; gcc: upstream's text zeroes the padding too; fuzz |

## Patch 1, the shim

| what | verdict | evidence |
|---|---|---|
| `WARN_ON`, `WARN_ON_ONCE`: counted, not logged | equivalent | fuzz (odd round counts); sgcheck |
| locks and RCU as no-ops | equivalent for one thread; DIFFERENT with more | read |
| `call_rcu` at once | equivalent for one thread: one schedule the kernel could produce | read; ASan on the fuzz runs |
| `kref`, `atomic64_inc_return` | equivalent | refcount_check against the kernel's text; fuzz k1 |
| allocation | equivalent | zeroize; allocations and frees traced in order in fuzz |
| clocks and randomness | equivalent: any value, which includes the kernel's | read |
| `crypto_memneq`, `crypto_xor`, `memzero_explicit` | equivalent | shimtest; fuzz k1 on `lib/crypto/memneq.c` and `utils.c`, overlapping buffers included; zeroize; directcheck |
| byte order, `get/put_unaligned`, `rol32` | equivalent on x86_64 | shimtest; read |
| `struct wg_peer`, `wg_peer_put` | equivalent for the fields used, the last reference included | read against peer.c; fuzz k1, with peers removed, also while hashed |
| public-key table | equivalent while `remote_static` stays as it was at init | shimtest; fuzz k1 on the kernel's `peerlookup.c` |
| index table | equivalent for one thread | shimtest; fuzz k1 |
| `struct sk_buff` | equivalent for cookie.c's reads | read; fuzz |
| rate limiter | not established: the answer is an input, and `ratelimiter.c` is not in scope | read |
| port of `lib/scatterlist.c` | equivalent for callers of this struct | sgcheck against the kernel's text; fuzz: any layout, against the linear AEAD; interpcheck |
| generic crypto variants | upstream's text, by the flags, so C1 has them too | x86asm; directcheck; kunit |

## Patch 1, known differences

Each is a construct that cannot stay in the unit, with the smallest edit that replaces it. Keeping it would block reasoning on ordinary paths.

| what stays different | exact trigger |
|---|---|
| Spinlocks, rw-semaphores, RCU and atomics are no-ops or plain accesses | more than one thread |
| `call_rcu` runs the callback inside the call, which is one schedule the kernel could produce | any `call_rcu`; it shows only with more than one thread |
| The barrier in `memzero_explicit` and `__crypto_memneq` is a call of `nondet_bytes` on 0 bytes, not an empty asm. No byte changes. In native runs `env.c` advances its generator once per call | every such call |
| `kfree_sensitive` zeroes the struct, not `ksize()` bytes | the slab's slack bytes past the struct, which nothing writes |
| A warning is counted in a global, not logged | any `WARN_ON` or `WARN_ON_ONCE` that fires |
| The public-key table is a list, which compares a peer's current key | a peer's `remote_static` changes after it is in the table, which no code does |
| The index table is a list, and removal clears `next` | an RCU reader on a removed entry, so more than one thread |
| `wg_ratelimiter_allow` returns a global | any call: the limiter is outside the code under test |
| The clocks read globals, and randomness is `nondet_*` | any call: any value, which includes the kernel's |
| `struct wg_peer` and `struct sk_buff` have the fields the code under test uses | code reading other fields; none in the unit |
| `struct scatterlist` has plain fields, with `u8 *page` for `struct page` | a caller that fills `page_link` or passes a `struct page`; none in the unit |

## Patch 2

| change | exact trigger | needed by |
|---|---|---|
| P22 | `poly1305_update`, `nbytes` of 2^32 or more, or 1 to 15 bytes buffered and `buflen + nbytes` of 2^32 or more | `ae_roundtrip`, `ae_xroundtrip`, `ae_split_poly1305`, `x_prim_poly1305`, `x_prim_aead`, `x_transport_order`, `x_transport_len` |
| P23 | `chacha_crypt`, `chacha20_crypt`, and so the AEAD, with a length of 2^32 or more | `ae_roundtrip`, `ae_xroundtrip`, `ae_split_chacha20`, `x_prim_aead`, `x_transport_order`, `x_transport_len` |
| `size_t` prototypes of both | the symbols' types differ, and a negative `int` argument converts to a value near 2^64, not near 2^32. No caller at the pin passes one: `lib/crypto/chacha20poly1305.c` passes `size_t`, `crypto/chacha.c` and `crypto/chacha20poly1305.c` pass `unsigned int` values | the same |
| the last random draws in `wg_shim_random_log`, `wg_shim_random_log_prev`, `wg_shim_random_u32`, which keeps copies of secrets in globals that nothing erases | any `get_random_bytes` or `get_random_u32` | `x_config_any`, `x_cookie_mac`, `x_cookie_reply`, `x_create_any`, `x_handshake`, `x_handshake_receive` |
| `wg_shim_allocs`, `wg_shim_alloc_failures`, `wg_shim_frees` | any `kzalloc` or `kfree` | `hs_begin_session_state`, `x_config_any`, `x_consume_initiation_any`, `x_consume_response_any`, `x_cookie_mac`, `x_cookie_reply`, `x_create_any`, `x_handshake`, `x_handshake_clear`, `x_handshake_receive`, `x_keypairs` |
| `wg_shim_peer_released` | a peer's last put | `x_config_any`, `x_consume_initiation_any`, `x_consume_response_any`, `x_cookie_mac`, `x_cookie_reply`, `x_create_any`, `x_handshake_clear`, `x_handshake_receive` |

Hunks of `diff -u` from C2 to C3 in the code under test: 5, all P22 or P23.

| file | `@@` | id | what | verdict | evidence |
|---|---|---|---|---|---|
| chacha.h | 86 | P23 | `size_t` prototypes | DIFFERENT at the trigger | above |
| poly1305.h | 61 | P22 | `size_t` prototype | DIFFERENT at the trigger | above |
| chacha.c | 39 | P23 | the chunk loop | DIFFERENT at the trigger | fixcheck, sm1, sm2, big |
| poly1305.c | 35 | P22 | the test for a full block | DIFFERENT at the trigger | fixcheck, big |
| poly1305.c | 52 | P22 | the bulk loop | DIFFERENT at the trigger | fixcheck, sm1, sm2, big |

## Fuzzing

`patch/difffuzz/` links two stages into one process and runs both on the same script of API calls. After every step it compares a hash of every observable: all output buffers with their canaries, the handshake, keypairs, cookies, the table in its order, reference counts, warnings, allocations and frees in order, and every `memzero_explicit` with its size. Failures are injected at the one allocation call and in `curve25519`, and the handshake state is changed from inside `curve25519` to stand for a concurrent writer. Peers are heap objects and can be removed, also while hashed. `chacha_crypt` runs on overlapping buffers and with odd round counts. Clocks take any value. The scatterlist AEAD runs on random layouts against the linear function.

**C1 against C2**, 31 minutes per build, libFuzzer with a shared corpus. Nothing may differ here.

| build | what | runs | failures |
|---|---|---|---|
| f1 | clang -O1, ASan+UBSan, kernel flags | 92,032 | none |
| f2 | clang -O2, ASan+UBSan, no kernel flags | 40,856 | none |
| f3 | clang -O3, no sanitizers, kernel flags | 206,007 | none |
| f4 | clang -O3, no sanitizers, no kernel flags | 209,869 | none |
| k1 | C1 on the kernel's `peerlookup.c`, `memneq.c`, `utils.c`, reference counts, `kref_release`, `rcu_release`; C2 on the shim | 93,461 | none |
| c1 | C2 compiled by ccomp, C1 by clang, clocks unrestricted | 178,674 | none |

Total: 820,899 runs. k1 does not change a peer's key after init, which no code does.

**C2 against C3**, 31 minutes per build. Nothing may differ below the triggers of P22 and P23, which no script reaches.

| build | what | runs | failures |
|---|---|---|---|
| f1 | clang -O1, ASan+UBSan, kernel flags | 98,962 | none |
| f3 | clang -O3, no sanitizers, kernel flags | 298,928 | none |
| c1 | C3 compiled by ccomp, C2 by clang, clocks unrestricted | 184,762 | none |
| sm1 | f1 with small limits (`chacha_crypt` 127, `poly1305_update` 16), so that the loops of the fixes iterate | 146,043 | none |
| sm2 | f1 with small limits (255, 50) | 141,595 | none |

Total: 870,290 runs. f2 and f4 of this lane differ from f1 and f3 only by flags: they replayed the corpus and did not fuzz on their own.

The corpus was then replayed through every build of each lane, the gcc builds g3, g3p, g2s and lc among them: 28,405 inputs through the 10 builds of C1 against C2, and 26,745 through the 11 of C2 against C3. No difference, no sanitizer report.

**Mutants** (`difffuzz.sh mutants`). The runner first replays the whole corpus through the unmutated build of each tree, and refuses to count anything unless that is clean. A kill counts only if the input that caused it fails again on the mutant and is clean on the unmutated build, so the mutant and nothing else made it fail. A timeout or running out of memory is undetermined, never a kill. Each kill records which comparison or sanitizer fired.

| lane | mutants | killed | survived | undetermined | false kills |
|---|---|---|---|---|---|
| `LANE=c1c2` | 60 | 58 | 2 | 0 | 0 |
| `LANE=c2c3`, which widen or break P22 and P23 | 7 | 7 | 0 | 0 | 0 |

The unmutated builds f1, sm1 and sm2 replayed 28,405 inputs clean first. Of the 58 kills of the first lane, 50 are a difference after a step, 5 an ASan report and 3 an abort of the driver's check of the scatterlist AEAD against the linear one, with 27 distinct reasons, the most frequent 8 of 58: the API call of each difference, or the function of each report, is one the mutant reaches. The 7 of the second lane have 5 distinct reasons: an out-of-bounds index in `poly1305_final`, a stack overflow in the load of a block, a heap overflow in `__crypto_xor`, and differences after the AEAD and ChaCha steps.

The survivors: P21b changes nothing, as `v[0]` is set right after the loop it shortens. `warn-a` takes the count out of `WARN_ON`, whose conditions the AEAD cannot reach; the second control of `sgcheck` catches it. P21c leaves a limb unset, so mutants are built with `-ftrivial-auto-var-init=pattern`, which makes it fail the same way each time.

**Coverage** (`difffuzz.sh cov`), on the final corpus. Of the 111 executable lines Patch 1 adds, 111 are reached. Of the 12 Patch 2 adds, 6 are reached on C3 and 12 with the small limits: the body of `chacha_crypt`'s chunk loop needs more than `UINT_MAX` bytes, and `big.sh` runs it at its real size. Lines that no patch adds and the corpus does not reach: `noise.c:272` to `274`, the second check under the lock, which needs a concurrent writer; `chacha20poly1305.c:240` and `352`, a length above `INT_MAX`; `poly1305-donna32.c:44`; `chacha.h:44` to `46`. In the shim: `wg_shim_warn` and six early returns of the scatterlist port (sgcheck covers them), and `refcount_inc` (refcount_check covers it).

## Specs

Specs that would stay false or stuck on C3: none found. These runs came before the proof, which now covers all specs but `x_prim_x25519` (README).

- At ordinary sizes: 39 of 39 pass on C3, 1,000 seeds, gcc with ASan and UBSan, and ccomp.
- At 4 GiB and more: all 15 scripted inputs to the specs that take lengths pass on C3.
- CompCert's interpreter on C3: no stuck state.

With P22 and P23 reversed out, 11 of the 15 inputs fail, on these eight specs: `ae_roundtrip`, `ae_xroundtrip`, `ae_split_chacha20`, `ae_split_poly1305`, `x_prim_poly1305`, `x_prim_aead`, `x_transport_order`, `x_transport_len`. That is why they are in Patch 2. `ae_fail_untouched`, `ae_split_blake2s` and `x_prim_blake2s` pass those inputs both ways.

Before the proof, the `code.v` files under `src/` were those of the earlier code: 37 of the 39 cones differed, so those proofs had to be built again (they are). The cones of `ae_split_poly1305` and `x_prim_poly1305` do not, though every spec's program links all units.
