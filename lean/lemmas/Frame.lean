module

prelude
public import Core

/-!
# Words whose cubes carry one another

Over the six lines of the prelude that name no letter; every exchange is a premise in the prelude's own form.

* The pass, the lap, the braid and the turn of words that carry one another: `pass`, `lap`, `braid`, `turn3`.
* The exchange as a carrying and back (`of_exchange`, `to_exchange`, `exchange_back`), and from the level of an odd
  power to that of the next one (`power_step`, `level`, `cubes`, `fifths`).
* At one frame `(p, q, r)`: `cube_carry`, `laps`, `turn`, `cubes_braid`, `lap6`. Three exchanges give six: `pair_1` to
  `pair_6` from a pair of opposite clauses and a third, `mixed_1` to `mixed_3`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Tristar3
namespace Frame

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
  (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
  (sym : ∀ a b : Word, K a b → K b a)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
  (tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e)))
  (trans : ∀ a b c : Word, K a b → K b c → K a c)
include pushM pullM sym nest tsen trans

/-! ### Three words that carry one another: the turn, the lap, the braid -/

/-- a word that swaps `x` and `y`, twice, passes `x` -/
theorem pass {a x y v w : Word} (h : K (tri a x v) (tri y a v)) (h' : K (tri a y w) (tri x a w)) :
    K (tri a a x) (tri x a a) := Core.carry_row pushM pullM sym nest tsen trans h' h

/-- the lap: `c` swaps `a` and `b`, and `a` carries `c` to `b`; then `c c` and `b b` are tied in front of every word -/
theorem lap {a b c u v w : Word} (h1 : K (tri c a u) (tri b c u)) (h2 : K (tri c b v) (tri a c v))
    (h3 : K (tri a c w) (tri b a w)) (V : Word) : K (tri c c V) (tri b b V) :=
  Core.every pushM pullM sym nest tsen trans (w := a) (trans _ _ _ (pass pushM pullM sym nest tsen trans h1 h2) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans h3 c) (Core.behind pushM pullM sym nest tsen trans h3 b))) V

/-- the braid: `a` carries `b` to `c`, `b` carries `a` to `c`, and the laps of `a` and `b` are tied -/
theorem braid {a b c u v w : Word} (h1 : K (tri a b u) (tri c a u)) (h2 : K (tri b a v) (tri c b v))
    (l : K (tri a a w) (tri b b w)) : K (tri a b a) (tri b a b) :=
  trans _ _ _ (Core.every pushM pullM sym nest tsen trans h1 a) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans l c) (sym _ _ (Core.every pushM pullM sym nest tsen trans h2 b)))

/-- the turn `a b`, three times, is the lap `a a`, three times -/
theorem turn3 {a b w : Word} (br : K (tri a b a) (tri b a b)) (p : K (tri a a b) (tri b a a))
    (l : K (tri a a w) (tri b b w)) (V : Word) :
    K (tri a b (tri a b (tri a b V))) (tri a a (tri a a (tri a a V))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans a b (trans _ _ _ (sym _ _ (tsen a b a b V)) (trans _ _ _ (pushM _ _ a V (sym _ _ br)) (tsen a a b a V))))
    (trans _ _ _ (trans _ _ _ (sym _ _ (tsen a b a a (tri b a V))) (trans _ _ _ (pushM _ _ a _ (sym _ _ p)) (tsen a a a b (tri b a V))))
      (Core.pushF pushM pullM sym nest tsen trans a a (trans _ _ _ (sym _ _ (tsen a b b a V)) (trans _ _ _ (pushM _ _ a V (sym _ _ (Core.every pushM pullM sym nest tsen trans l a)))
        (tsen a a a a V)))))

/-! ### The cube: a word three times -/

/-- a word passes its own cube -/
theorem own (a V : Word) : K (tri (tri a a a) a V) (tri a (tri a a a) V) := nest a a a a V

/-- a word twice, three times, is its cube twice -/
theorem six (a V : Word) : K (tri a a (tri a a (tri a a V))) (tri (tri a a a) (tri a a a) V) :=
  trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans a a a a (tri a a V))) (trans _ _ _ (sym _ _ (tsen (tri a a a) a a a V)) (Core.refl pushM pullM sym nest tsen trans _))

/-- the cube of a row and a word it passes -/
theorem cube_row {m n t : Word} (h : K (tri m n t) (tri t m n)) :
    K (tri (tri m n t) (tri m n t) (tri m n t)) (tri m n (tri m n (tri m n (tri t t t)))) :=
  trans _ _ _ (Core.glue pushM pullM sym nest tsen trans m n t (tri m n t) (tri m n t)) (Core.pushF pushM pullM sym nest tsen trans m n
    (trans _ _ _ (sym _ _ (nest t m n t (tri m n t))) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans t (tri m n t) (sym _ _ h))
      (trans _ _ _ (Core.glue pushM pullM sym nest tsen trans m n t t (tri m n t)) (Core.pushF pushM pullM sym nest tsen trans m n
        (trans _ _ _ (sym _ _ (tsen t t m n t)) (trans _ _ _ (pushM _ _ t t (sym _ _ h)) (trans _ _ _ (sym _ _ (nest t m n t t))
          (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans t t (sym _ _ h)) (Core.glue pushM pullM sym nest tsen trans m n t t t))))))))))

/-- the exchange `[p q [q q q]] ~ [q q [q r q]]` says that the cube of `q` carries `r` to `p` -/
theorem of_exchange {p q r : Word} (e : K (tri p q (tri q q q)) (tri q q (tri q r q))) (V : Word) :
    K (tri (tri q q q) r V) (tri p (tri q q q) V) :=
  Core.every pushM pullM sym nest tsen trans (w := q) (trans _ _ _ (Core.glue pushM pullM sym nest tsen trans q q q r q) (trans _ _ _ (sym _ _ e) (sym _ _ (tsen p q q q q)))) V

/-- and back -/
theorem to_exchange {p q r w : Word} (h : K (tri (tri q q q) r w) (tri p (tri q q q) w)) (V : Word) :
    K (tri p q (tri q q V)) (tri q q (tri q r V)) :=
  trans _ _ _ (sym _ _ (tsen p q q q V)) (trans _ _ _ (sym _ _ (Core.every pushM pullM sym nest tsen trans h V)) (Core.glue pushM pullM sym nest tsen trans q q q r V))

/-! ### A frame: three words and their cubes, the cube of each swapping the two others -/

/-- the level theorem's step: a carrier with a central row in front carries the same -/
theorem past {m n t t' a b w : Word} (c : K (tri m n b) (tri b m n)) (e : K t' (tri m n t))
    (h : K (tri t a w) (tri b t w)) (V : Word) : K (tri t' a V) (tri b t' V) :=
  Core.carry_tie pushM pullM sym nest tsen trans (sym _ _ e) (Core.refl pushM pullM sym nest tsen trans a) (Core.refl pushM pullM sym nest tsen trans b) (Core.carry_past pushM pullM sym nest tsen trans c h a) V

/-- a row that passes a word passes itself in front of the word -/
theorem row {m n r : Word} (h : K (tri m n r) (tri r m n)) : K (tri m n (tri m n r)) (tri (tri m n r) m n) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans m n h) (sym _ _ (Core.glue pushM pullM sym nest tsen trans m n r m n))

/-- a central row put in front of three words of a frame: the cube of `[m n p]` carries `[m n q]` to `[m n r]` when the
cube of `p` carries `q` to `r` -/
theorem shift {m n p q r w : Word} (hp : K (tri m n p) (tri p m n)) (hr : K (tri m n r) (tri r m n))
    (h : K (tri (tri p p p) q w) (tri r (tri p p p) w)) (V : Word) :
    K (tri (tri (tri m n p) (tri m n p) (tri m n p)) (tri m n q) V)
      (tri (tri m n r) (tri (tri m n p) (tri m n p) (tri m n p)) V) :=
  past pushM pullM sym nest tsen trans (row pushM pullM sym nest tsen trans hr) (cube_row pushM pullM sym nest tsen trans hp) (Core.carry_past pushM pullM sym nest tsen trans (row pushM pullM sym nest tsen trans hr) (Core.carry_past pushM pullM sym nest tsen trans (row pushM pullM sym nest tsen trans hr)
    (Core.carry_rowed pushM pullM sym nest tsen trans (Core.row_word pushM pullM sym nest tsen trans hp hp hp) h m) m) m) V


/-- a carrier whose lap passes `a` carries back: if `t` carries `a` to `b` and `t t` passes `a`, `t` carries `b` to `a` -/
theorem back {t a b v : Word} (h : K (tri t a v) (tri b t v)) (l : K (tri t t a) (tri a t t)) (V : Word) :
    K (tri t b V) (tri a t V) :=
  Core.every pushM pullM sym nest tsen trans (w := t) (trans _ _ _ (sym _ _ (Core.behind pushM pullM sym nest tsen trans h t)) l) V

/-- the exchange read back, at the lap of its pivot -/
theorem exchange_back {p q r : Word} (e : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (l : K (tri (tri q q q) (tri q q q) r) (tri r (tri q q q) (tri q q q))) (V : Word) :
    K (tri r q (tri q q V)) (tri q q (tri q p V)) :=
  to_exchange pushM pullM sym nest tsen trans (back pushM pullM sym nest tsen trans (of_exchange pushM pullM sym nest tsen trans e q) l q) V

/-! ### Every odd level, by one step of two: the cube of every odd power of `q` carries the words that `q q q` carries -/

/-- the lap of `q`, its cube twice, passes `p`, when the cube of `q` swaps `p` and `r` -/
theorem lap_pass {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q))) :
    K (tri (tri q q q) (tri q q q) p) (tri p (tri q q q) (tri q q q)) :=
  pass pushM pullM sym nest tsen trans (of_exchange pushM pullM sym nest tsen trans e2 q) (of_exchange pushM pullM sym nest tsen trans e1 q)

/-- `q q` passes the next power of `q` -/
theorem power_row {q s : Word} (h : K (tri q q s) (tri s q q)) :
    K (tri q q (tri q q s)) (tri (tri q q s) q q) := row pushM pullM sym nest tsen trans h

/-- the step of two: if the cube of `s` carries `r` to `p`, so does the cube of `[q q s]` -/
theorem power_step {p q r s w : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q))) (hs : K (tri q q s) (tri s q q))
    (h : K (tri (tri s s s) r w) (tri p (tri s s s) w)) (V : Word) :
    K (tri (tri (tri q q s) (tri q q s) (tri q q s)) r V) (tri p (tri (tri q q s) (tri q q s) (tri q q s)) V) :=
  past pushM pullM sym nest tsen trans (lap_pass pushM pullM sym nest tsen trans e1 e2) (trans _ _ _ (cube_row pushM pullM sym nest tsen trans hs) (six pushM pullM sym nest tsen trans q (tri s s s))) h V

/-- the clause of a level, in the form of the exchange, from what the cube carries: at the powers `P`, `S`, `R` -/
theorem level {P R S w : Word} (h : K (tri (tri S S S) R w) (tri P (tri S S S) w)) (V : Word) :
    K (tri P S (tri S S V)) (tri S S (tri S R V)) := to_exchange pushM pullM sym nest tsen trans h V

/-- the clauses at the cubes, from the two exchanges at one pivot -/
theorem cubes {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q))) (V : Word) :
    K (tri (tri p p p) (tri q q q) (tri (tri q q q) (tri q q q) V))
      (tri (tri q q q) (tri q q q) (tri (tri q q q) (tri r r r) V)) :=
  have h := power_step pushM pullM sym nest tsen trans e1 e2 (Core.refl pushM pullM sym nest tsen trans _) (of_exchange pushM pullM sym nest tsen trans e1 q) q
  level pushM pullM sym nest tsen trans (Core.carry_word pushM pullM sym nest tsen trans h h h V) V

/-- the clauses at the fifth powers `[q q [q q q]]`: the step twice -/
theorem fifths {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q))) (V : Word) :
    K (tri (tri p p (tri p p p)) (tri q q (tri q q q)) (tri (tri q q (tri q q q)) (tri q q (tri q q q)) V))
      (tri (tri q q (tri q q q)) (tri q q (tri q q q)) (tri (tri q q (tri q q q)) (tri r r (tri r r r)) V)) :=
  have h := power_step pushM pullM sym nest tsen trans e1 e2 (row pushM pullM sym nest tsen trans (Core.refl pushM pullM sym nest tsen trans _))
    (power_step pushM pullM sym nest tsen trans e1 e2 (Core.refl pushM pullM sym nest tsen trans _) (of_exchange pushM pullM sym nest tsen trans e1 q) q) q
  level pushM pullM sym nest tsen trans (Core.carry_word pushM pullM sym nest tsen trans h h (Core.carry_word pushM pullM sym nest tsen trans h h h V) V) V

/-! ### The six exchanges of three words: turn, lap, half twists -/

/-- the cubes carry one another as they carry the words -/
theorem cube_carry {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (V : Word) :
    K (tri (tri q q q) (tri r r r) V) (tri (tri p p p) (tri q q q) V) :=
  Core.carry_word pushM pullM sym nest tsen trans (of_exchange pushM pullM sym nest tsen trans e1 q) (of_exchange pushM pullM sym nest tsen trans e1 q) (of_exchange pushM pullM sym nest tsen trans e1 q) V

/-- the laps of `p` and `q` are tied: three exchanges -/
theorem laps {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q)))
    (e3 : K (tri p r (tri r r r)) (tri r r (tri r q r))) (V : Word) :
    K (tri (tri q q q) (tri q q q) V) (tri (tri p p p) (tri p p p) V) :=
  lap pushM pullM sym nest tsen trans (cube_carry pushM pullM sym nest tsen trans e1 V) (cube_carry pushM pullM sym nest tsen trans e2 V) (cube_carry pushM pullM sym nest tsen trans e3 V) V

/-- the turn: one word for the three pairs, `q³ r³ ~ p³ q³` -/
theorem turn {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (V : Word) :
    K (tri p p (tri p q (tri q q V))) (tri q q (tri q r (tri r r V))) :=
  trans _ _ _ (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans p p (sym _ _ (tsen p q q q V))) (sym _ _ (Core.glue pushM pullM sym nest tsen trans p p p (tri q q q) V)))
    (trans _ _ _ (sym _ _ (cube_carry pushM pullM sym nest tsen trans e1 V)) (trans _ _ _ (Core.glue pushM pullM sym nest tsen trans q q q (tri r r r) V) (Core.pushF pushM pullM sym nest tsen trans q q (tsen q r r r V))))

/-- three words the three of which are carried by the cubes of one another: the cubes of a frame braid -/
theorem cubes_braid {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q)))
    (e3 : K (tri p r (tri r r r)) (tri r r (tri r q r)))
    (e4 : K (tri r p (tri p p p)) (tri p p (tri p q p))) :
    K (tri (tri p p p) (tri q q q) (tri p p p)) (tri (tri q q q) (tri p p p) (tri q q q)) :=
  braid pushM pullM sym nest tsen trans (cube_carry pushM pullM sym nest tsen trans e4 p) (cube_carry pushM pullM sym nest tsen trans e2 p) (sym _ _ (laps pushM pullM sym nest tsen trans e1 e2 e3 p))

/-- the laps in letters: `q⁶ ~ p⁶` -/
theorem lap6 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q)))
    (e3 : K (tri p r (tri r r r)) (tri r r (tri r q r))) (V : Word) :
    K (tri q q (tri q q (tri q q V))) (tri p p (tri p p (tri p p V))) :=
  trans _ _ _ (six pushM pullM sym nest tsen trans q V) (trans _ _ _ (laps pushM pullM sym nest tsen trans e1 e2 e3 V) (sym _ _ (six pushM pullM sym nest tsen trans p V)))

/-- the merge: `[q q p]` and `[p p r]` in front of a word are the turn `q³ p³`, by one use of one exchange -/
theorem merge {p q r : Word} (e : K (tri q p (tri p p p)) (tri p p (tri p r p))) (V : Word) :
    K (tri q q (tri p p (tri p r V))) (tri q q (tri q p (tri p p V))) :=
  Core.pushF pushM pullM sym nest tsen trans q q (sym _ _ (Core.every4 pushM pullM sym nest tsen trans e V))

/-- the law of the merged words `[q q p]`, `[p p r]`, `[r r q]`: `[q q p] [p p r] ~ [p p r] [r r q]`, by the turn -/
theorem merged {p q r : Word} (e : K (tri q p (tri p p p)) (tri p p (tri p r p)))
    (e' : K (tri p r (tri r r r)) (tri r r (tri r q r))) (V : Word) :
    K (tri q q (tri p p (tri p r V))) (tri p p (tri r r (tri r q V))) :=
  trans _ _ _ (merge pushM pullM sym nest tsen trans e V) (trans _ _ _ (turn pushM pullM sym nest tsen trans e V) (sym _ _ (merge pushM pullM sym nest tsen trans e' V)))

/-! ### Three exchanges give the six, unless they are a cyclic triple -/

/-- a row tied to the lap of `a` passes `a` -/
theorem lap_own {a m n w : Word} (l : K (tri m n w) (tri (tri a a a) (tri a a a) w)) : K (tri m n a) (tri a m n) :=
  trans _ _ _ (Core.every pushM pullM sym nest tsen trans l a) (trans _ _ _ (Core.carry_row pushM pullM sym nest tsen trans (own pushM pullM sym nest tsen trans a a) (own pushM pullM sym nest tsen trans a a)) (sym _ _ (Core.behind pushM pullM sym nest tsen trans l a)))

/-- `b` swaps `a` and `c`, and `c` carries `b` to `a`: the lap of `b` is tied to that of `a` by `lap`, and to that of `c`
too -/
theorem lap_third {a b c u v w : Word} (h1 : K (tri b c u) (tri a b u)) (h2 : K (tri b a v) (tri c b v))
    (h3 : K (tri c b w) (tri a c w)) (V : Word) : K (tri b b V) (tri c c V) :=
  have l := lap pushM pullM sym nest tsen trans h1 h2 h3 c
  -- `a` carries `c` to `b`, for `a c ~ c b ~ b a`; its lap passes `c`, so it carries `b` to `c`
  lap pushM pullM sym nest tsen trans h2 h1 (back pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (Core.every pushM pullM sym nest tsen trans h3 a)) (sym _ _ (Core.every pushM pullM sym nest tsen trans h2 a)))
    (trans _ _ _ (sym _ _ l) (trans _ _ _ (pass pushM pullM sym nest tsen trans h1 h2) (Core.behind pushM pullM sym nest tsen trans l c))) V) V

/-- three exchanges: two at the pivot `q`, and `p` carrying `r` to `q`; the third pivot by carrying the third exchange
across `q³` -/
theorem pair_1 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q)))
    (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) :
    K (tri q r (tri r r r)) (tri r r (tri r p r)) :=
  to_exchange pushM pullM sym nest tsen trans (Core.carry_carry pushM pullM sym nest tsen trans (cube_carry pushM pullM sym nest tsen trans e2 q) (of_exchange pushM pullM sym nest tsen trans e1 q) (own pushM pullM sym nest tsen trans q q) (of_exchange pushM pullM sym nest tsen trans e3 q) q) r

theorem pair_2 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q)))
    (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) :
    K (tri r p (tri p p p)) (tri p p (tri p q p)) :=
  have h1 := cube_carry pushM pullM sym nest tsen trans e1 q
  have h2 := cube_carry pushM pullM sym nest tsen trans e2 q
  have h3 := trans _ _ _ (sym _ _ h2) (sym _ _ (cube_carry pushM pullM sym nest tsen trans e3 q))
  exchange_back pushM pullM sym nest tsen trans e3 (lap_own pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (lap pushM pullM sym nest tsen trans h1 h2 h3 q)) (lap_third pushM pullM sym nest tsen trans h1 h2 h3 q))) p

theorem pair_3 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q)))
    (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) :
    K (tri p r (tri r r r)) (tri r r (tri r q r)) :=
  have h1 := cube_carry pushM pullM sym nest tsen trans e1 q
  have h2 := cube_carry pushM pullM sym nest tsen trans e2 q
  have h3 := trans _ _ _ (sym _ _ h2) (sym _ _ (cube_carry pushM pullM sym nest tsen trans e3 q))
  exchange_back pushM pullM sym nest tsen trans (pair_1 pushM pullM sym nest tsen trans e1 e2 e3) (lap_own pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (lap_third pushM pullM sym nest tsen trans h1 h2 h3 q)) (lap pushM pullM sym nest tsen trans h1 h2 h3 q))) r

/-- two at the pivot `q`, and `p` carrying `q` to `r` -/
theorem pair_4 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q)))
    (e3 : K (tri r p (tri p p p)) (tri p p (tri p q p))) :
    K (tri p r (tri r r r)) (tri r r (tri r q r)) :=
  to_exchange pushM pullM sym nest tsen trans (Core.carry_carry pushM pullM sym nest tsen trans (cube_carry pushM pullM sym nest tsen trans e2 q) (own pushM pullM sym nest tsen trans q q) (of_exchange pushM pullM sym nest tsen trans e1 q) (of_exchange pushM pullM sym nest tsen trans e3 q) q) r

theorem pair_5 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q)))
    (e3 : K (tri r p (tri p p p)) (tri p p (tri p q p))) :
    K (tri q p (tri p p p)) (tri p p (tri p r p)) :=
  exchange_back pushM pullM sym nest tsen trans e3 (lap_own pushM pullM sym nest tsen trans (sym _ _ (lap pushM pullM sym nest tsen trans (cube_carry pushM pullM sym nest tsen trans e1 q) (cube_carry pushM pullM sym nest tsen trans e2 q)
    (cube_carry pushM pullM sym nest tsen trans (pair_4 pushM pullM sym nest tsen trans e1 e2 e3) q) q))) p

theorem pair_6 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q)))
    (e3 : K (tri r p (tri p p p)) (tri p p (tri p q p))) :
    K (tri q r (tri r r r)) (tri r r (tri r p r)) :=
  have e4 := pair_4 pushM pullM sym nest tsen trans e1 e2 e3
  exchange_back pushM pullM sym nest tsen trans e4 (lap_own pushM pullM sym nest tsen trans (sym _ _ (lap_third pushM pullM sym nest tsen trans (cube_carry pushM pullM sym nest tsen trans e1 q) (cube_carry pushM pullM sym nest tsen trans e2 q)
    (cube_carry pushM pullM sym nest tsen trans e4 q) q))) r

/-- one at each pivot, not all of one sense -/
theorem mixed_1 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri p r (tri r r r)) (tri r r (tri r q r)))
    (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) :
    K (tri r q (tri q q q)) (tri q q (tri q p q)) :=
  have h3 := cube_carry pushM pullM sym nest tsen trans e2 q
  exchange_back pushM pullM sym nest tsen trans e1 (lap_own pushM pullM sym nest tsen trans (lap_third pushM pullM sym nest tsen trans (cube_carry pushM pullM sym nest tsen trans e1 q) (trans _ _ _ (sym _ _ (cube_carry pushM pullM sym nest tsen trans e3 q)) (sym _ _ h3))
    h3 q)) q

theorem mixed_2 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri p r (tri r r r)) (tri r r (tri r q r)))
    (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) :
    K (tri q r (tri r r r)) (tri r r (tri r p r)) :=
  have h3 := cube_carry pushM pullM sym nest tsen trans e2 q
  exchange_back pushM pullM sym nest tsen trans e2 (lap_own pushM pullM sym nest tsen trans (sym _ _ (lap_third pushM pullM sym nest tsen trans (cube_carry pushM pullM sym nest tsen trans e1 q)
    (trans _ _ _ (sym _ _ (cube_carry pushM pullM sym nest tsen trans e3 q)) (sym _ _ h3)) h3 q))) r

theorem mixed_3 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri p r (tri r r r)) (tri r r (tri r q r)))
    (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) :
    K (tri r p (tri p p p)) (tri p p (tri p q p)) :=
  have h3 := cube_carry pushM pullM sym nest tsen trans e2 q
  have h2 := trans _ _ _ (sym _ _ (cube_carry pushM pullM sym nest tsen trans e3 q)) (sym _ _ h3)
  exchange_back pushM pullM sym nest tsen trans e3 (lap_own pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (lap pushM pullM sym nest tsen trans (cube_carry pushM pullM sym nest tsen trans e1 q) h2 h3 q))
    (lap_third pushM pullM sym nest tsen trans (cube_carry pushM pullM sym nest tsen trans e1 q) h2 h3 q))) p

end Frame
end Tristar3
