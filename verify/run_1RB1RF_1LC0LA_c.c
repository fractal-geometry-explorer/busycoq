/* combs of Run_1RB1RF_1LC0LA_Phases.v with GMP's mpn_addmul_1 and threads (and AVX-512, where there is any).
   Row i: r + sum_j c_j * (k_(i+j) >> w), as (sum_j c_j k_(i+j) + r 2^w - sum_j c_j (k_(i+j) mod 2^w)) / 2^w.
   Rows with a coefficient or r of more than 63 bits, w outside 1..63, or a negative result come back as None: OCaml does those. */
#define CAML_NAME_SPACE
#include <caml/mlvalues.h>
#include <caml/memory.h>
#include <caml/alloc.h>
#include <caml/custom.h>
#include <gmp.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <zarith.h>
#include <immintrin.h>
typedef unsigned __int128 u128; typedef __int128 i128;
#define MAXC 64
#define CH 256
typedef struct { const mp_limb_t *p; size_t n; mp_limb_t s; } num;      /* a natural number; p = &s for a small one */
typedef struct { int nc; long r; long c[MAXC]; mp_limb_t *out; size_t cap; long size; } row;   /* size: -1 = left to OCaml */
static num *K; static row *W; static int w_; static long nrow, nnum; static long nxt;
static void dorow(long i) {
  row *q = &W[i]; if (q->size < 0) return; int nc = q->nc; if (i + nc > nnum) nc = nnum - i;
  size_t L = 0; i128 d = (i128)q->r * ((i128)1 << w_); mp_limb_t m = ((mp_limb_t)1 << w_) - 1;
  for (int j = 0; j < nc; j++) { num *x = &K[i+j]; if (x->n > L) L = x->n; if (x->n) d -= (i128)q->c[j] * (i128)(x->p[0] & m); }
  L += 3; mp_limb_t P[CH], N[CH], D[CH]; u128 cp = d > 0 ? (u128)d : 0, cn = d < 0 ? (u128)(-d) : 0; mp_limb_t *out = q->out;
  for (size_t l = 0; l < L; l += CH) {
    size_t e = L - l < CH ? L - l : CH;                                  /* the last piece may be shorter than 2 limbs */
    mp_limb_t *A[2] = {P, N}; u128 c0[2] = {cp, cn}, hi[2] = {0, 0};
    for (int s = 0; s < 2; s++) { memset(A[s], 0, e * 8); A[s][0] = (mp_limb_t)c0[s]; if (e > 1) A[s][1] = (mp_limb_t)(c0[s] >> 64); else hi[s] = c0[s] >> 64; }
    for (int j = 0; j < nc; j++) { long c = q->c[j]; num *x = &K[i+j]; if (!c || x->n <= l) continue; int s = c < 0;
      size_t g = x->n - l < e ? x->n - l : e; mp_limb_t cy = mpn_addmul_1(A[s], x->p + l, g, c < 0 ? -(mp_limb_t)c : (mp_limb_t)c);
      if (g < e) cy = mpn_add_1(A[s] + g, A[s] + g, e - g, cy); hi[s] += cy; }
    cp = hi[0]; cn = hi[1] + mpn_sub_n(D, P, N, e);
    mp_limb_t low = mpn_rshift(out + l, D, e, w_); if (l) out[l-1] |= low; else if (low) { q->size = -1; return; } }
  if (cp != cn) { q->size = -1; return; }
  while (L && !out[L-1]) L--; q->size = L; }
/* The same sums with 52-bit digits (AVX-512 IFMA and VBMI), for coefficients that are small after a common power of 2 is taken out.
   GR rows at a time, a slice of SD digits after the other, so that the digits of the GR + MAXC numbers stay in the cache. */
#define SD 1024
#define SW (SD/8*52/8)          /* words in a slice */
#define GR 32
#define M52 ((1UL << 52) - 1)
#define AVX __attribute__((target("avx512f,avx512bw,avx512vl,avx512dq,avx512ifma,avx512vbmi")))
typedef struct { unsigned long cy, hp; long qp; int sh; size_t nd; int on; long c[MAXC]; i128 d; } cur;
static int fast_ = -1;
AVX static size_t unpack(unsigned long *o, const mp_limb_t *p, size_t n) {       /* n words, at most SW, to digits; returns the number of groups of 8 */
  unsigned char ix[64]; long sh[8]; for (int j = 0; j < 8; j++) { for (int y = 0; y < 8; y++) ix[8*j+y] = 52*j/8 + y; sh[j] = 52*j%8; }
  const __m512i I = _mm512_loadu_si512(ix), S = _mm512_loadu_si512(sh), M = _mm512_set1_epi64(M52); const char *q = (const char *)p; long left = 8*n; size_t g = 0;
  for (; left > 0; left -= 52, q += 52, g++) { __m512i x = left >= 64 ? _mm512_loadu_si512(q) : _mm512_maskz_loadu_epi8(~0UL >> (64 - left), q);
    _mm512_storeu_si512(o + 8*g, _mm512_and_si512(_mm512_srlv_epi64(_mm512_permutexvar_epi8(I, x), S), M)); }
  return g; }
AVX static void pack(mp_limb_t *o, const unsigned long *d) {                     /* SD digits to SW words */
  unsigned char ix[64]; memset(ix, 0, 64); for (int l = 0; l < 4; l++) for (int y = 0; y < 13; y++) ix[13*l+y] = 16*l + y;
  const __m512i I = _mm512_loadu_si512(ix); char *q = (char *)o;
  for (int g = 0; g < SD/8; g++, q += 52) { __m512i x = _mm512_loadu_si512(d + 8*g), y = _mm512_unpackhi_epi64(x, x);      /* y: the odd digits, twice */
    x = _mm512_or_si512(_mm512_maskz_mov_epi64(0x55, x), _mm512_sllv_epi64(_mm512_srlv_epi64(y, _mm512_set_epi64(12,0,12,0,12,0,12,0)), _mm512_set_epi64(0,52,0,52,0,52,0,52)));
    _mm512_mask_storeu_epi8(q, (1UL << 52) - 1, _mm512_permutexvar_epi8(I, x)); } }
static unsigned long *rings[64]; static size_t *gns[64];    /* one per thread, kept from call to call */
AVX static void group(long a, long b, int id) {
  unsigned long *ring = rings[id]; size_t *gn = gns[id]; long e = b + MAXC < nnum ? b + MAXC : nnum; cur u[GR]; size_t top = 0; int mc = 0;
  if (!ring) { ring = aligned_alloc(64, (GR + MAXC) * (SD + 8) * 8); gn = malloc((GR + MAXC) * sizeof(size_t)); if (!ring || !gn) abort(); rings[id] = ring; gns[id] = gn; }
  for (long i = a; i < b; i++) { row *q = &W[i]; cur *v = &u[i-a]; memset(v, 0, sizeof *v); int nc = q->nc; if (i + nc > nnum) nc = nnum - i; size_t L = 0; unsigned long all = 1UL << w_;
    if (q->size < 0) continue;
    for (int j = 0; j < nc; j++) all |= q->c[j] < 0 ? -(unsigned long)q->c[j] : (unsigned long)q->c[j];
    int s = __builtin_ctzl(all), ok = L < 1; i128 d = (i128)q->r * ((i128)1 << w_); mp_limb_t m = ((mp_limb_t)1 << w_) - 1;
    for (int j = 0; j < nc; j++) { num *x = &K[i+j]; v->c[j] = q->c[j] >> s; if (v->c[j] > (long)M52 || v->c[j] < -(long)M52) ok = 0; if (x->n > L) L = x->n; if (x->n) d -= (i128)q->c[j] * (i128)(x->p[0] & m); }
    { i128 y = d >> s; if (y >= (i128)1 << 108 || y < -((i128)1 << 108)) ok = 0; }
    if (!ok || L < 24) { dorow(i); continue; }
    q->nc = nc; if (nc > mc) mc = nc; v->d = d >> s; v->sh = w_ - s; v->on = 1; v->nd = L; if (L > top) top = L; }
  if (!top) return; if (e > b + mc) e = b + mc;
  unsigned long bf[SD + 16] __attribute__((aligned(64))); unsigned long *dg = bf + 8; mp_limb_t D[SW]; const __m512i M = _mm512_set1_epi64(M52), NM = _mm512_set1_epi64(~M52), Z = _mm512_setzero_si512();
  for (size_t l = 0; l < top + 3; l += SW) {
    for (long q = a; q < e; q++) { num *x = &K[q]; gn[q-a] = x->n <= l ? 0 : unpack(ring + (q-a)*(SD+8), x->p + l, x->n - l < SW ? x->n - l : SW); }
    for (long i = a; i < b; i++) { cur *v = &u[i-a]; row *q = &W[i]; if (!v->on || l >= v->nd + 3) continue;
      const unsigned long *P[MAXC]; size_t G[MAXC]; __m512i C[MAXC]; int s[MAXC], k = 0;
      for (int j = 0; j < q->nc; j++) { long c = v->c[j]; size_t g = gn[i+j-a]; if (!c || !g) continue; P[k] = ring + (i+j-a)*(SD+8); G[k] = g > SD/8 ? SD/8 : g; s[k] = c < 0; C[k++] = _mm512_set1_epi64(c < 0 ? -c : c); }
      size_t gm = SD/8; for (int j = 0; j < k; j++) if (G[j] < gm) gm = G[j];
      __m512i hp = _mm512_maskz_set1_epi64(128, v->hp), qp = _mm512_maskz_set1_epi64(128, v->qp); __mmask8 bad = 0;
      for (size_t g = 0; g < SD/8; g++) { __m512i A0 = Z, A1 = Z, B0 = Z, B1 = Z;
        for (int j = 0; j < k; j++) { if (g >= gm && g >= G[j]) continue; __m512i x = _mm512_load_si512(P[j] + 8*g);
          if (s[j]) { A1 = _mm512_madd52lo_epu64(A1, x, C[j]); B1 = _mm512_madd52hi_epu64(B1, x, C[j]); } else { A0 = _mm512_madd52lo_epu64(A0, x, C[j]); B0 = _mm512_madd52hi_epu64(B0, x, C[j]); } }
        __m512i B = _mm512_sub_epi64(B0, B1), d = _mm512_add_epi64(_mm512_sub_epi64(A0, A1), _mm512_alignr_epi64(B, hp, 7)); hp = B;
        if (!l && !g) d = _mm512_add_epi64(d, _mm512_set_epi64(0,0,0,0,0,0, (long)(v->d >> 52), (long)(v->d & (i128)M52)));
        __m512i c = _mm512_srai_epi64(d, 52); d = _mm512_add_epi64(_mm512_and_si512(d, M), _mm512_alignr_epi64(c, qp, 7)); qp = c;
        bad |= _mm512_test_epi64_mask(d, NM); _mm512_store_si512(dg + 8*g, d); }
      v->hp = _mm512_cvtsi512_si32(Z); { unsigned long t[8]; _mm512_storeu_si512(t, hp); v->hp = t[7]; _mm512_storeu_si512(t, qp); v->qp = (long)t[7]; }
      long cy = (long)v->cy; if (bad || cy) { for (int y = 0; y < SD; y++) { long t = (long)dg[y] + cy; dg[y] = (unsigned long)t & M52; cy = t >> 52; } v->cy = (unsigned long)cy; }
      pack(D, dg); size_t w = v->nd + 3 - l < SW ? v->nd + 3 - l : SW; mp_limb_t low = 0; for (size_t y = w; y < SW; y++) low |= D[y];
      int end = l + w == v->nd + 3; if (end && (low || v->cy || v->hp || v->qp || D[w-1])) { q->size = -1; v->on = 0; continue; }
      if (v->sh) { low = mpn_rshift(q->out + l, D, w, v->sh); if (l) q->out[l-1] |= low; else if (low) { q->size = -1; v->on = 0; continue; } } else memcpy(q->out + l, D, 8*w);
      if (end) { size_t L = v->nd + 3; while (L && !q->out[L-1]) L--; q->size = L; } } } }
static void *work(void *a) { int id = (int)(long)a; for (;;) { long i = __atomic_fetch_add(&nxt, GR, __ATOMIC_RELAXED); if (i >= nrow) return 0; long e = i + GR < nrow ? i + GR : nrow;
  if (fast_) group(i, e, id); else for (long j = i; j < e; j++) dorow(j); } }
/* rows lo..hi-1 of the arrays ra : (Z.t * Z.t list) array and ka : Z.t array. A large result is written straight into a new number:
   a custom block with sign and length, then the words (the layout of Zarith 1.14; words after the length are allowed there). */
static struct custom_operations *zops;
#define HEAD(v) (*(mp_limb_t *)Data_custom_val(v))
#define LIMB(v) ((mp_limb_t *)Data_custom_val(v) + 1)
CAMLprim value combs_batch(value vw, value ra, value ka, value vlo, value vhi, value vt) {
  CAMLparam2(ra, ka); CAMLlocal3(res, z, some); long lo = Long_val(vlo), hi = Long_val(vhi), n = Wosize_val(ka); w_ = Long_val(vw); int nt = Long_val(vt);
  if (!zops) { mp_limb_t two[2] = {1, 1}; mpz_t y; y->_mp_alloc = y->_mp_size = 2; y->_mp_d = two; z = ml_z_from_mpz(y); zops = Custom_ops_val(z); }
  nrow = hi - lo; nnum = n - lo < nrow + MAXC ? n - lo : nrow + MAXC; K = malloc((nnum+1) * sizeof(num)); W = malloc((nrow+1) * sizeof(row)); int okw = w_ >= 1 && w_ <= 63;
  for (long i = 0; i < nnum; i++) { value v = Field(ka, lo+i); num *x = &K[i];
    if (Is_long(v)) { long y = Long_val(v); if (y < 0) okw = 0; x->s = y; x->n = y != 0; } else { if (HEAD(v) >> 63) okw = 0; x->n = HEAD(v); } }
  size_t tot = 0; res = caml_alloc(nrow, 0);
  for (long i = 0; i < nrow; i++) { row *q = &W[i]; value p = Field(ra, lo+i); q->size = 0; q->nc = 0; q->r = 0; if (!okw || !Is_long(Field(p,0))) q->size = -1; else q->r = Long_val(Field(p,0));
    for (value l = Field(p,1); Is_block(l); l = Field(l,1)) { value c = Field(l,0); if (!Is_long(c) || q->nc == MAXC) { q->size = -1; break; } q->c[q->nc++] = Long_val(c); }
    size_t L = 0; for (int j = 0; j < q->nc && i + j < nnum; j++) if (K[i+j].n > L) L = K[i+j].n; q->cap = L + 3; tot += q->cap;
    if (q->size >= 0) { z = caml_alloc_custom(zops, (1 + q->cap) * 8, 0, 1); HEAD(z) = 0; some = caml_alloc_small(1, 0); Field(some, 0) = z; Store_field(res, i, some); } }
  /* no allocation from here to the end of the threads: the addresses stay */
  for (long i = 0; i < nnum; i++) { value v = Field(ka, lo+i); K[i].p = Is_long(v) ? &K[i].s : LIMB(v); }
  for (long i = 0; i < nrow; i++) if (W[i].size >= 0) W[i].out = LIMB(Field(Field(res, i), 0));
  if (fast_ < 0) { __builtin_cpu_init(); fast_ = __builtin_cpu_supports("avx512ifma") && __builtin_cpu_supports("avx512vbmi") && !getenv("SLOW"); }
  nxt = 0; if (nt < 2 || tot < 4000) work(0); else { pthread_t th[64]; if (nt > 64) nt = 64; for (int j = 1; j < nt; j++) if (pthread_create(&th[j], 0, work, (void *)(long)j)) abort(); work(0); for (int j = 1; j < nt; j++) pthread_join(th[j], 0); }
  for (long i = 0; i < nrow; i++) { if (W[i].size < 0) Store_field(res, i, Val_int(0)); else if (W[i].size > 1) HEAD(Field(Field(res, i), 0)) = W[i].size;
    else { mpz_t y; mp_limb_t one = W[i].size ? W[i].out[0] : 0; y->_mp_alloc = 1; y->_mp_size = W[i].size; y->_mp_d = &one; z = ml_z_from_mpz(y); some = caml_alloc_small(1, 0); Field(some, 0) = z; Store_field(res, i, some); for (long j = i+1; j < nrow; j++) if (W[j].size >= 0) W[j].out = LIMB(Field(Field(res, j), 0)); } }
  free(K); free(W); CAMLreturn(res); }
CAMLprim value combs_batch_b(value *a, int n) { (void)n; return combs_batch(a[0],a[1],a[2],a[3],a[4],a[5]); }
