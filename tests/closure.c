/* The closure of the eleven rules and the join on the words of odd length up to a bound, from a premise: the closure of the class
 * Closure of collapse.py, written in C so that it reaches seventeen letters. Its rules: the exchange b a a a ~ a a a t
 * (a, b, t the three letters), as the first four letters of a word of five and as its last four; the premise; a context
 * of two letters put around a tie (one letter on each side, both in front, both behind); the pull, which takes such a
 * context off two words of one class and ties what remains; and the join, u x u ~ v y v with x x x ~ y y y giving
 * u ~ v. They are applied until nothing new is tied, or the goal is. Without the join they are the eleven rules.
 *
 * build:  cc -O2 -o closure closure.c
 * run:    ./closure [LMAX [U V ...]]     ./closure sweep     ./closure mirror     ./closure frames [join]
 *         ./closure eleven     ./closure six
 *
 * ./closure [LMAX [U V ...]]: the closure from each premise U ~ V to LMAX letters, and whether it ties x and y. With no
 * premise given it starts from xyxyz ~ zyzyx and from its reverse zyxyx ~ xyzyz: the two classes, under the renaming
 * of the letters, of the six pairs of length five whose collapse is read in the group. The rules are unchanged by a
 * renaming, so the closure from a renamed premise is the renamed closure, and the two premises stand for the six
 * pairs. With no LMAX it runs to seventeen letters (this mode alone takes about 1.5 GB of memory). Each line gives the
 * number of classes at each odd length; a premise passes when its closure ends with x and y apart, and, from the two
 * premises at seventeen letters, with 3, 27, 204, 1446, 10098, 69885, 481911, 3317457, 22826403 classes at 1, 3, ...,
 * 17 letters.
 *
 * ./closure sweep: the 21,321 pairs of distinct elements of Q6 of length five (its 207 classes are those of the closure
 * from no premise), of which the heap of the three reflections separates 14,283: at each pair the heap separates, the
 * collapse x ~ y from the pair, over the eleven rules within 7, 9 and 11 letters, then with the join within 7, 9, ...,
 * 17 letters. It is derived at 14,277, at 13,812 over the eleven rules within 11 letters, and not within 17 letters at
 * six pairs, those of the class of xyxyz ~ zyzyx. ./closure mirror: at each of the 21,321 pairs u, v, the step that the reverses of u and
 * v tied give u ~ v, within the same bounds: derived at 21,315, at 21,135 over the eleven rules, and not within 17
 * letters at the same six. The rules are unchanged by a renaming and by reading backwards, so each runs at one pair of each class under
 * the renamings, the exchange of the two words and reading backwards, counted with its class. Each takes about two
 * minutes.
 *
 * ./closure frames: the frames of three words u_x, u_y, u_z of three letters, one in each orbit of the relabellings of
 * the letters inside the words and the permutations of the three places (619, each the least triple of its orbit, as
 * in frames3.py); 6 are solutions (the six exchanges u_p u_q^3 ~ u_q^3 u_r hold in Q6), 122 have two equal words, five
 * of them solutions, the frames (u, u, u), and 496 remain. At each of the 496, over the eleven rules with the six exchanges in front of every word (u_p u_q^3 w ~
 * u_q^3 u_r w, put at each tail letter w), within 13 letters and then 15, the first that holds of: the letters tied,
 * the three words tied, or conjugate to the cubes, p u_a ~ a^3 p at each letter a for some word p (at a p of odd
 * length, with each letter behind: p u_a y ~ a^3 p y). The letters are tied at 309 frames (266 within 13), the words
 * at 26 (21), conjugate to the cubes at 97 (86), and none of these within 15 letters at 64. It takes about fifteen
 * minutes. ./closure frames join then runs the eleven rules and the join, at each of the 64, within 13 letters and then
 * 15: the letters tied at 3, the words at 1, conjugate to the cubes at 9, within 13 letters at 11 of the 13.
 *
 * ./closure eleven: the eleven rules alone within 7, 9, ..., 17 letters at the seven classes of pairs of length five
 * where the coset enumerations of collapse.py find no model (its C6): x ~ y is derived from xyxzy ~ yzyxz (12 pairs)
 * within 13 letters and from xyxxy ~ yxyyx (6) within 17, so 13,830 pairs collapse over the eleven rules, and not from
 * the other five classes (27 pairs) within 17 letters; two of those five hold in the model in A7 of collapse.py C6, so
 * 15 pairs are open. It takes about seven minutes.
 *
 * ./closure six: the second stage of the collapse at the six pairs of the classes of xyxyz ~ zyzyx and its reverse. At
 * the premise zyzyx ~ xyxyz with U ~ W, U = x^6 yyzzxxzzx and W = xzzxxzzxzzxxzzz, the palindrome pair that the join
 * gives from [U y U] ~ [W y W], and at the premise zyxyx ~ xyzyz with U = x^6 yxzzxxzzy and W = xxyxxyyxxyzzxxx, the
 * eleven rules tie x and y within 15 letters; from the premise alone, within 15 letters, they do not, with the join
 * either. The first stage, [U y U] ~ [W y W] from the premise, is a product of two conjugates in the group and is not
 * read here; lean/results/Collapse5.lean compiles it. It takes about twenty seconds.
 *
 * The last line is ALL True or ALL False. run.py does not run this program: it needs a C compiler, and more time than
 * the checks in Python. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXLEN 19   /* 3^19 words still fit in 32 bits */

typedef struct { uint32_t a, b; uint8_t n; } Tie;
typedef struct { uint64_t key; uint32_t u; } Slot;

static int LMAX;
static uint64_t P3[2 * MAXLEN + 4];
static uint32_t *uf[MAXLEN + 1];
static Tie *queue;                 /* the ties whose contexts are still to be tied */
static size_t qh, qt, qcap;
static int32_t *first;             /* the pulls: at each class, the first remainder met, plus one */
static Slot *slots;                /* the join: at each key, the first u met */
static uint64_t ncap, nslots;
static int nbits;
static uint64_t merges;
static const char *LETTERS = "xyz";

static void *grow(void *p, size_t bytes) {
  p = realloc(p, bytes);
  if (!p) { fprintf(stderr, "out of memory\n"); exit(2); }
  return p;
}

static uint32_t enc(const char *w) {
  uint32_t r = 0;
  for (; *w; w++) {
    const char *c = strchr(LETTERS, *w);
    if (!c) { fprintf(stderr, "a word of x, y and z: %s\n", w); exit(1); }
    r = r * 3 + (uint32_t)(c - LETTERS);
  }
  return r;
}

static inline uint32_t find(int n, uint32_t x) {
  uint32_t *u = uf[n];
  while (u[x] != x) { u[x] = u[u[x]]; x = u[x]; }
  return x;
}

static void tie(int n, uint64_t a, uint64_t b) {
  uint32_t ra = find(n, (uint32_t)a), rb = find(n, (uint32_t)b);
  if (ra == rb) return;
  if (ra < rb) uf[n][rb] = ra; else uf[n][ra] = rb;
  merges++;
  if (n + 2 > LMAX) return;
  if (qt == qcap) { qcap = qcap ? 2 * qcap : (size_t)1 << 20; queue = grow(queue, qcap * sizeof *queue); }
  queue[qt].a = (uint32_t)a; queue[qt].b = (uint32_t)b; queue[qt].n = (uint8_t)n; qt++;
}

/* the contexts: every tie at length n gives its 27 contexts at length n + 2 */
static void flush(void) {
  while (qh < qt) {
    Tie t = queue[qh++];
    uint64_t p = P3[t.n], a = t.a, b = t.b;
    for (uint64_t x = 0; x < 3; x++)
      for (uint64_t y = 0; y < 3; y++) {
        tie(t.n + 2, x * 3 * p + a * 3 + y, x * 3 * p + b * 3 + y);
        tie(t.n + 2, (x * 3 + y) * p + a, (x * 3 + y) * p + b);
        tie(t.n + 2, a * 9 + x * 3 + y, b * 9 + x * 3 + y);
      }
  }
  qh = qt = 0;
}

/* the pulls: two words of one class with the same context of two letters have tied remainders */
static void pulls(void) {
  for (int n = 3; n <= LMAX; n += 2) {
    uint64_t p1 = P3[n - 1], p2 = P3[n - 2];
    for (int kind = 0; kind < 3; kind++)
      for (uint64_t c = 0; c < 9; c++) {
        memset(first, 0, P3[n] * sizeof *first);
        for (uint64_t u = 0; u < p2; u++) {
          uint64_t w = kind == 0 ? (c / 3) * p1 + u * 3 + c % 3 : kind == 1 ? c * p2 + u : u * 9 + c;
          uint32_t r = find(n, (uint32_t)w);
          if (!first[r]) first[r] = (int32_t)(u + 1);
          else if ((uint64_t)first[r] - 1 != u) tie(n - 2, (uint64_t)first[r] - 1, u);
        }
      }
  }
}

static void clear_slots(uint64_t count) {
  nslots = 1; nbits = 0;
  while (nslots < 2 * count) { nslots <<= 1; nbits++; }
  if (nslots > ncap) { ncap = nslots; slots = grow(slots, ncap * sizeof *slots); }
  for (uint64_t i = 0; i < nslots; i++) slots[i].key = UINT64_MAX;
}

/* the first u met at key, or u itself when the key is new */
static uint32_t met(uint64_t key, uint32_t u) {
  uint64_t h = nbits ? (key * 11400714819323198485ULL) >> (64 - nbits) : 0;
  while (slots[h].key != UINT64_MAX && slots[h].key != key) h = (h + 1) & (nslots - 1);
  if (slots[h].key == UINT64_MAX) { slots[h].key = key; slots[h].u = u; }
  return slots[h].u;
}

/* the join: u x u ~ v y v and x x x ~ y y y give u ~ v; with x x x past LMAX, only y = x */
static void joins(void) {
  for (int m = 1; m <= LMAX; m += 2)
    for (int k = 1; 2 * m + k <= LMAX; k += 2) {
      int n = 2 * m + k;
      uint64_t pm = P3[m], pk = P3[k];
      if (3 * k <= LMAX) clear_slots(pm * pk);
      for (uint64_t x = 0; x < pk; x++) {
        uint64_t xk = 0;
        if (3 * k <= LMAX) xk = find(3 * k, (uint32_t)((x * pk + x) * pk + x));
        else clear_slots(pm);
        for (uint64_t u = 0; u < pm; u++) {
          uint64_t key = ((uint64_t)find(n, (uint32_t)((u * pk + x) * pm + u)) << 32) | xk;
          uint32_t f = met(key, (uint32_t)u);
          if (f != u) tie(m, f, u);
        }
      }
    }
}

static int JOIN = 1;

static void exchange(void) {
  const char *perms[6] = {"xyz", "xzy", "yxz", "yzx", "zxy", "zyx"};
  for (int i = 0; i < 6; i++) {
    uint64_t p = (uint64_t)(perms[i][0] - 'x'), q = (uint64_t)(perms[i][1] - 'x'), r = (uint64_t)(perms[i][2] - 'x');
    uint64_t bqqq = ((p * 3 + q) * 3 + q) * 3 + q, qqqr = ((q * 3 + q) * 3 + q) * 3 + r;
    for (uint64_t z = 0; z < 3; z++) {
      tie(5, bqqq * 3 + z, qqqr * 3 + z);
      tie(5, z * 81 + bqqq, z * 81 + qqqr);
    }
  }
}

/* the closure to lmax letters from the premise u ~ v (pn letters), until the goal a ~ b (gn letters) is tied or nothing
 * new is; the number of rounds of pulls, contexts and joins */
static void start(int lmax) {
  LMAX = lmax;
  for (int n = 1; n <= LMAX; n += 2)
    for (uint64_t i = 0; i < P3[n]; i++) uf[n][i] = (uint32_t)i;
  merges = 0;
  exchange();
}

static int saturate(int gn, uint32_t a, uint32_t b) {
  flush();
  int rounds = 0;
  while (find(gn, a) != find(gn, b)) {
    uint64_t before = merges;
    rounds++;
    pulls(); flush();
    if (JOIN) { joins(); flush(); }
    if (merges == before) break;
  }
  return rounds;
}

static int closure(int lmax, int pn, uint32_t u, uint32_t v, int gn, uint32_t a, uint32_t b) {
  start(lmax);
  if (pn) tie(pn, u, v);
  return saturate(gn, a, b);
}

static int goal_tied(int gn, uint32_t a, uint32_t b) { return find(gn, a) == find(gn, b); }

/* the closure from u ~ v to LMAX letters; it passes when x and y end apart and, given expected, the classes at the
 * lengths 1, 3, ..., LMAX are those numbers */
static int premise(const char *u, const char *v, const uint64_t *expected) {
  int n = (int)strlen(u);
  int rounds = closure(LMAX, n, enc(u), enc(v), 1, 0, 1);
  int apart = !goal_tied(1, 0, 1), counts = 1;
  uint64_t c[MAXLEN + 1];
  for (int k = 1; k <= LMAX; k += 2) {
    c[k] = 0;
    for (uint64_t i = 0; i < P3[k]; i++) c[k] += find(k, (uint32_t)i) == i;
    if (expected) counts &= c[k] == expected[k / 2];
  }
  printf("%s %s ~ %s to %d letters, %d rounds: classes", apart && counts ? "PASS" : "FAIL", u, v, LMAX, rounds);
  for (int k = 1; k <= LMAX; k += 2) printf(" %d:%llu", k, (unsigned long long)c[k]);
  printf("; x and y %s\n", apart ? "apart" : "tied");
  fflush(stdout);
  return apart && counts;
}

/* ---- the pairs of length five */
static uint32_t Q6[243];   /* the class of each word of five letters in Q6: its least word */

static uint32_t relabel(uint32_t w, const int *p, int back) {
  int d[5];
  for (int i = 4; i >= 0; i--) { d[i] = p[w % 3]; w /= 3; }
  uint32_t r = 0;
  for (int i = 0; i < 5; i++) r = r * 3 + (uint32_t)d[back ? 4 - i : i];
  return r;
}

static int heap(uint32_t w) {   /* the reflection s_a s_b s_c s_d s_e is s_(a - b + c - d + e) */
  int d[5], h = 0;
  for (int i = 4; i >= 0; i--) { d[i] = (int)(w % 3); w /= 3; }
  for (int i = 0; i < 5; i++) h += i % 2 ? 3 - d[i] : d[i];
  return h % 3;
}

static void word(uint32_t w, char *out) {
  for (int i = 4; i >= 0; i--) { out[i] = LETTERS[w % 3]; w /= 3; }
  out[5] = 0;
}

static void wordn(uint32_t w, int n, char *out) {
  for (int i = n - 1; i >= 0; i--) { out[i] = LETTERS[w % 3]; w /= 3; }
  out[n] = 0;
}

/* the least of the classes in Q6 of the pairs the relabellings, reading backwards and the exchange give from u, v */
static uint32_t pair_key(uint32_t u, uint32_t v) {
  static const int perms[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
  uint32_t best = UINT32_MAX;
  for (int p = 0; p < 6; p++)
    for (int back = 0; back < 2; back++) {
      uint32_t a = Q6[relabel(u, perms[p], back)], b = Q6[relabel(v, perms[p], back)];
      uint32_t k = a < b ? a * 243 + b : b * 243 + a;
      if (k < best) best = k;
    }
  return best;
}

static int pairs(int mirror) {
  static const int perms[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
  JOIN = 1;
  closure(5, 0, 0, 0, 1, 0, 1);
  for (uint32_t w = 0; w < 243; w++) Q6[w] = find(5, w);
  uint32_t reps[243]; int nrep = 0;
  for (uint32_t w = 0; w < 243; w++) if (Q6[w] == w) reps[nrep++] = w;
  static uint64_t weight[243 * 243];
  uint64_t total = 0, separated = 0;
  for (int i = 0; i < nrep; i++)
    for (int j = i + 1; j < nrep; j++) {
      int sep = heap(reps[i]) != heap(reps[j]);
      total++; separated += sep;
      if (!mirror && !sep) continue;
      weight[pair_key(reps[i], reps[j])]++;
    }
  printf("%s %d classes of five letters in Q6, %llu pairs, the heap separating %llu\n",
         nrep == 207 && total == 21321 && separated == 14283 ? "PASS" : "FAIL", nrep, (unsigned long long)total,
         (unsigned long long)separated);
  int ok = nrep == 207 && total == 21321 && separated == 14283;
  /* tally[0][bound]: over the eleven rules; tally[1][bound]: with the join; open: neither within 17 */
  uint64_t tally[2][19] = {{0}}, open = 0, classes = 0;
  uint32_t six = pair_key(enc("xyxyz"), enc("zyzyx"));   /* the class of xyxyz ~ zyzyx */
  int others_open = 0;
  char su[6], sv[6];
  for (uint32_t k = 0; k < 243 * 243; k++) {
    if (!weight[k]) continue;
    uint32_t u = k / 243, v = k % 243;
    classes++;
    uint32_t ru = relabel(u, perms[0], 1), rv = relabel(v, perms[0], 1);
    int done = 0;
    for (int join = 0; join < 2 && !done; join++)
      for (int bound = 7; bound <= (join ? 17 : 11) && !done; bound += 2) {
        JOIN = join;
        if (mirror) closure(bound, 5, ru, rv, 5, u, v);
        else closure(bound, 5, u, v, 1, 0, 1);
        if (mirror ? goal_tied(5, u, v) : goal_tied(1, 0, 1)) {
          tally[join][bound] += weight[k]; done = 1;
          if (bound > 11) {
            word(u, su); word(v, sv);
            printf("  %s ~ %s: derived with the join within %d letters\n", su, sv, bound);
          }
        }
      }
    if (!done) {
      open += weight[k];
      others_open += k != six;
      word(u, su); word(v, sv);
      printf("  %s ~ %s (%llu pairs): not derived within 17 letters\n", su, sv, (unsigned long long)weight[k]);
    }
    fflush(stdout);
  }
  uint64_t eleven = 0, twelve = 0;
  for (int b = 7; b <= 17; b += 2) { eleven += tally[0][b]; twelve += tally[1][b]; }
  printf("  %llu classes of pairs; over the eleven rules within 7, 9, 11 letters: %llu, %llu, %llu; with the join "
         "within 7, 9, ..., 17: %llu, %llu, %llu, %llu, %llu, %llu\n", (unsigned long long)classes,
         (unsigned long long)tally[0][7], (unsigned long long)tally[0][9], (unsigned long long)tally[0][11],
         (unsigned long long)tally[1][7], (unsigned long long)tally[1][9], (unsigned long long)tally[1][11],
         (unsigned long long)tally[1][13], (unsigned long long)tally[1][15], (unsigned long long)tally[1][17]);
  int counts = (mirror ? eleven + twelve == 21315 && eleven == 21135 : eleven + twelve == 14277 && eleven == 13812)
               && open == 6 && weight[six] == 6 && !others_open;
  if (mirror)
    printf("%s the mirror step derived at %llu of the %llu pairs (%llu over the eleven rules within 11 letters), not "
           "within 17 letters at %llu, the class of xyxyz ~ zyzyx\n", counts ? "PASS" : "FAIL",
           (unsigned long long)(eleven + twelve), (unsigned long long)total, (unsigned long long)eleven,
           (unsigned long long)open);
  else
    printf("%s the collapse derived at %llu of the %llu pairs the heap separates (%llu over the eleven rules within "
           "11 letters), not within 17 letters at %llu, the class of xyxyz ~ zyzyx\n", counts ? "PASS" : "FAIL",
           (unsigned long long)(eleven + twelve), (unsigned long long)separated, (unsigned long long)eleven,
           (unsigned long long)open);
  return ok && counts;
}


/* ---- the eleven rules at the classes of pairs of five letters where collapse.py's enumerations find no model (C6) */
static int eleven(void) {
  static const char *named[7][2] = {{"xyxzy", "yzyxz"}, {"xyxxy", "yxyyx"}, {"xxyxz", "zyxyy"}, {"xyxyz", "zyzyx"},
                                    {"xyxzx", "yxyzy"}, {"xyzxy", "yzxyz"}, {"xyzyx", "yxzxy"}};
  static const int expect[7] = {13, 17, 0, 0, 0, 0, 0};          /* the least bound that derives x ~ y; 0 none to 17 */
  static const uint64_t size[7] = {12, 6, 6, 6, 6, 6, 3};
  JOIN = 1;
  closure(5, 0, 0, 0, 1, 0, 1);
  for (uint32_t w = 0; w < 243; w++) Q6[w] = find(5, w);
  uint32_t reps[243]; int nrep = 0;
  for (uint32_t w = 0; w < 243; w++) if (Q6[w] == w) reps[nrep++] = w;
  int ok = nrep == 207;
  uint64_t derived = 0, within13 = 0, within17 = 0, open = 0;
  char su[6], sv[6];
  for (int i = 0; i < 7; i++) {
    uint32_t key = pair_key(enc(named[i][0]), enc(named[i][1])), u = key / 243, v = key % 243;
    uint64_t weight = 0;
    for (int a = 0; a < nrep; a++)
      for (int b = a + 1; b < nrep; b++) weight += pair_key(reps[a], reps[b]) == key;
    JOIN = 0;
    int at = 0;
    for (int bound = 7; bound <= 17 && !at; bound += 2) {
      closure(bound, 5, u, v, 1, 0, 1);
      if (goal_tied(1, 0, 1)) at = bound;
    }
    word(u, su); word(v, sv);
    printf("%s %s ~ %s (%llu pairs): over the eleven rules ", at == expect[i] && weight == size[i] ? "PASS" : "FAIL",
           su, sv, (unsigned long long)weight);
    if (at) printf("x ~ y within %d letters, not within %d\n", at, at - 2);
    else printf("x and y apart within 17 letters\n");
    fflush(stdout);
    ok &= at == expect[i] && weight == size[i];
    if (at) derived += weight; else open += weight;
    if (at == 13) within13 += weight;
    if (at == 17) within17 += weight;
  }
  int counts = derived == 18 && within13 == 12 && within17 == 6 && open == 27;
  printf("%s over the eleven rules %llu more pairs collapse (%llu within 13 letters, %llu within 17), %llu with the "
         "13812 of the sweep within 11 letters; %llu not within 17 letters\n", counts ? "PASS" : "FAIL",
         (unsigned long long)derived, (unsigned long long)within13, (unsigned long long)within17,
         (unsigned long long)(13812 + derived), (unsigned long long)open);
  return ok && counts;
}


/* ---- the second stage of the six pairs: the premise and the palindrome pair U ~ W that the join gives */
static int six(void) {
  static const char *cls[2][4] = {{"zyzyx", "xyxyz", "xxxxxxyyzzxxzzx", "xzzxxzzxzzxxzzz"},
                                  {"zyxyx", "xyzyz", "xxxxxxyxzzxxzzy", "xxyxxyyxxyzzxxx"}};
  int ok = 1;
  for (int i = 0; i < 2; i++) {
    int rounds[3], tied[3];
    for (int c = 0; c < 3; c++) {   /* 0: both premises, eleven rules; 1: the premise alone; 2: it alone, with the join */
      JOIN = c == 2;
      start(15);
      tie(5, enc(cls[i][0]), enc(cls[i][1]));
      if (c == 0) tie(15, enc(cls[i][2]), enc(cls[i][3]));
      rounds[c] = saturate(1, 0, 1);
      tied[c] = goal_tied(1, 0, 1);
    }
    int pass = tied[0] && !tied[1] && !tied[2];
    printf("%s %s ~ %s and %s ~ %s, eleven rules, 15 letters: x and y %s (%d rounds); the first premise alone: %s, "
           "with the join: %s\n", pass ? "PASS" : "FAIL", cls[i][0], cls[i][1], cls[i][2], cls[i][3],
           tied[0] ? "tied" : "apart", rounds[0], tied[1] ? "tied" : "apart", tied[2] ? "tied" : "apart");
    fflush(stdout);
    ok &= pass;
  }
  return ok;
}


/* ---- the frames of three words of three letters */
static uint32_t cat(uint32_t a, int nb, uint32_t b) { return (uint32_t)(a * P3[nb] + b); }

static uint32_t cube(uint32_t w) { return cat(cat(w, 3, w), 3, w); }

/* the frame's six exchanges u_p u_q^3 w ~ u_q^3 u_r w in front of every word w: at each tail letter, 13 letters */
static void frame_premises(const uint32_t *u) {
  static const int ord[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
  for (int o = 0; o < 6; o++) {
    uint32_t a = cat(u[ord[o][0]], 9, cube(u[ord[o][1]])), b = cat(cube(u[ord[o][1]]), 3, u[ord[o][2]]);
    for (uint32_t c = 0; c < 3; c++) tie(13, cat(a, 1, c), cat(b, 1, c));
  }
}

/* the kind the closure gives the frame: 1 the letters tied, 2 one word, 3 conjugate to the cubes (p u_a ~ a^3 p at
 * each letter a, for some word p, of no letters when u_a ~ a^3 at each a; at a p of odd length, p u_a y ~ a^3 p y at
 * each letter y behind), 0 none of these. The p found first is a witness: the kind does not depend on it */
static int kind(const uint32_t *u, uint32_t *conj, int *conjlen) {
  if (goal_tied(1, 0, 1)) return 1;
  if (goal_tied(3, u[0], u[1]) && goal_tied(3, u[1], u[2])) return 2;
  uint32_t cubes[3] = {0, 13, 26};   /* xxx, yyy, zzz */
  for (int l = 0; l + 3 <= LMAX; l++) {
    int tail = l % 2, n = l + 3 + tail;
    if (n > LMAX) continue;
    for (uint32_t p = 0; p < P3[l]; p++) {
      int ok = 1;
      for (int a = 0; a < 3 && ok; a++)
        for (uint32_t y = 0; y < (tail ? 3u : 1u) && ok; y++) {
          uint32_t left = cat(p, 3, u[a]), right = cat(cubes[a], l, p);
          if (tail) { left = cat(left, 1, y); right = cat(right, 1, y); }
          ok = goal_tied(n, left, right);
        }
      if (ok) { *conj = p; *conjlen = l; return 3; }
    }
  }
  return 0;
}

static uint32_t wperm(uint32_t w, const int *s) {
  return (uint32_t)(s[w / 9] * 9 + s[(w / 3) % 3] * 3 + s[w % 3]);
}

static int frames(int withjoin) {
  static const int perms[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
  JOIN = 0;
  closure(13, 0, 0, 0, 1, 0, 1);   /* Q6 at 13 letters: the closure from no premise */
  uint32_t *q6 = grow(NULL, P3[13] * sizeof(uint32_t));
  for (uint64_t i = 0; i < P3[13]; i++) q6[i] = find(13, (uint32_t)i);
  int nframes = 0, nsol = 0, nsoleq = 0, nequal = 0, nrest = 0;
  int tally[4][2] = {{0}}, jtally[4][2] = {{0}}, odd = 0;
  for (uint32_t t = 0; t < 19683; t++) {
    uint32_t u[3] = {t / 729, (t / 27) % 27, t % 27}, least = t;
    for (int s = 0; s < 6; s++)
      for (int pi = 0; pi < 6; pi++) {
        uint32_t v[3];
        for (int i = 0; i < 3; i++) v[i] = wperm(u[perms[pi][i]], perms[s]);
        uint32_t k = v[0] * 729 + v[1] * 27 + v[2];
        if (k < least) least = k;
      }
    if (least != t) continue;
    nframes++;
    int sol = 1;
    static const int ord[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
    for (int o = 0; o < 6; o++) {
      uint32_t a = cat(u[ord[o][0]], 9, cube(u[ord[o][1]])), b = cat(cube(u[ord[o][1]]), 3, u[ord[o][2]]);
      sol &= q6[cat(a, 1, 0)] == q6[cat(b, 1, 0)];
    }
    nsol += sol;
    if (u[0] == u[1] || u[1] == u[2] || u[0] == u[2]) { nequal++; nsoleq += sol; continue; }
    if (sol) continue;
    nrest++;
    int k = 0, bound = 13;
    uint32_t p = 0; int pl = 0;
    for (bound = 13; bound <= 15 && !k; bound += 2) {
      start(bound);
      frame_premises(u);
      saturate(1, 0, 1);
      k = kind(u, &p, &pl);
      if (k) tally[k][bound == 15]++;
    }
    if (k == 3 && pl % 2) odd++;
    if (!k) tally[0][1]++;
    if (k || !withjoin) continue;
    /* the eleven rules and the join, at the frames none of the three kinds reached within 15 letters */
    JOIN = 1;
    for (bound = 13; bound <= 15 && !k; bound += 2) {
      start(bound);
      frame_premises(u);
      saturate(1, 0, 1);
      k = kind(u, &p, &pl);
      if (k) jtally[k][bound == 15]++;
    }
    JOIN = 0;
    if (k) {
      char s0[4], s1[4], s2[4];
      wordn(u[0], 3, s0); wordn(u[1], 3, s1); wordn(u[2], 3, s2);
      printf("  with the join: %s,%s,%s %s within %d letters\n", s0, s1, s2,
             k == 1 ? "collapse" : k == 2 ? "one word" : "conjugate to the cubes", bound - 2);
      fflush(stdout);
    }
  }
  free(q6);
  int ok = nframes == 619 && nsol == 6 && nequal == 122 && nsoleq == 5 && nrest == 496;
  printf("%s %d frames: %d solutions, %d with two equal words (%d of them solutions), %d others\n", ok ? "PASS" : "FAIL",
         nframes, nsol, nequal, nsoleq, nrest);
  printf("  within 13 letters: collapse %d, one word %d, conjugate to the cubes %d; within 15 more: %d, %d, %d; "
         "none of these within 15: %d; conjugators of odd length %d\n", tally[1][0], tally[2][0], tally[3][0],
         tally[1][1], tally[2][1], tally[3][1], tally[0][1], odd);
  int c = tally[1][0] + tally[1][1], w = tally[2][0] + tally[2][1], g = tally[3][0] + tally[3][1];
  int counts = c == 309 && w == 26 && g == 97 && tally[0][1] == 64 && tally[1][0] == 266 && tally[2][0] == 21
               && tally[3][0] == 86;
  printf("%s over the eleven rules, the six exchanges in front of every word: collapse %d, one word %d, conjugate "
         "to the cubes %d, none of these within 15 letters %d\n", counts ? "PASS" : "FAIL", c, w, g, tally[0][1]);
  if (withjoin) {
    int jc = jtally[1][0] + jtally[1][1], jw = jtally[2][0] + jtally[2][1], jg = jtally[3][0] + jtally[3][1];
    int j13 = jtally[1][0] + jtally[2][0] + jtally[3][0], j15 = jtally[1][1] + jtally[2][1] + jtally[3][1];
    int jcounts = jc == 3 && jw == 1 && jg == 9 && j13 == 11 && j15 == 2;
    printf("%s with the join, at those %d: collapse %d, one word %d, conjugate to the cubes %d; %d within 13 letters, "
           "%d more within 15\n", jcounts ? "PASS" : "FAIL", tally[0][1], jc, jw, jg, j13, j15);
    counts &= jcounts;
  }
  return ok && counts;
}

int main(int argc, char **argv) {
  int mode = argc < 2 ? 0 : !strcmp(argv[1], "sweep") ? 1 : !strcmp(argv[1], "mirror") ? 2
             : !strcmp(argv[1], "frames") ? 3 : !strcmp(argv[1], "eleven") ? 4 : !strcmp(argv[1], "six") ? 5 : 0;
  int top = mode == 3 || mode == 5 ? 15 : mode ? 17 : argc > 1 ? atoi(argv[1]) : 17;
  if (top < 5 || top > MAXLEN || top % 2 == 0) { fprintf(stderr, "LMAX: odd, from 5 to %d\n", MAXLEN); return 1; }
  if (!mode && argc > 2 && argc % 2 == 1) {
    fprintf(stderr, "usage: closure [LMAX [U V ...]] | sweep | mirror | frames [join] | eleven | six\n"); return 1;
  }
  for (int i = 2; !mode && i < argc; i += 2)
    if (strlen(argv[i]) != strlen(argv[i + 1]) || strlen(argv[i]) % 2 == 0 || (int)strlen(argv[i]) > top) {
      fprintf(stderr, "a premise: two words of one odd length, at most LMAX\n"); return 1;
    }
  P3[0] = 1;
  for (int i = 1; i < 2 * MAXLEN + 4; i++) P3[i] = P3[i - 1] * 3;
  for (int n = 1; n <= top; n += 2) uf[n] = grow(NULL, P3[n] * sizeof(uint32_t));
  first = grow(NULL, P3[top] * sizeof *first);
  LMAX = top;
  int all = 1;
  if (mode == 3) all = frames(argc > 2 && !strcmp(argv[2], "join"));
  else if (mode == 4) all = eleven();
  else if (mode == 5) all = six();
  else if (mode) all = pairs(mode == 2);
  else if (argc > 2)
    for (int i = 2; i < argc; i += 2) all &= premise(argv[i], argv[i + 1], NULL);
  else {
    /* the classes at 1, 3, ..., 17 letters, the same from both premises; asserted at the default bound alone */
    static const uint64_t expected[9] = {3, 27, 204, 1446, 10098, 69885, 481911, 3317457, 22826403};
    const char *fixed[4] = {"xyxyz", "zyzyx", "zyxyx", "xyzyz"};
    for (int i = 0; i < 4; i += 2) all &= premise(fixed[i], fixed[i + 1], LMAX == 17 ? expected : NULL);
  }
  printf("ALL %s\n", all ? "True" : "False");
  return all ? 0 : 1;
}
