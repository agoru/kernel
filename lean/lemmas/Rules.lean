module

prelude
public import Frame

/-!
# What `Core` and `Frame` give at a bond, a third letter and a power

Over the six lines of the prelude that name no letter; every exchange is a premise in the prelude's own form.

* A tie pushed in the three places at once (`cong`), the clause behind a word (`clause_behind`), tied carriers (`carriers`) and far words (`far`); the bond of a gluing
  (`bond`, `bond_clause`, `bond_behind`); the clause at tied letters (`clause_tie`) and the third letter (`third`).
* Tied powers (`powers`), laps of mixed letters, and the step back to a lower power (`laps_mixed`, `power_back`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Tristar3
namespace Rules

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
  (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
  (sym : ∀ a b : Word, K a b → K b a)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
  (tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e)))
  (trans : ∀ a b c : Word, K a b → K b c → K a c)
include pushM pullM sym nest tsen trans

/-- a tie pushed in the three places at once -/
theorem cong {u u' c c' v v' : Word} (hu : K u u') (hc : K c c') (hv : K v v') : K (tri u c v) (tri u' c' v') :=
  trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans c v hu) (trans _ _ _ (pushM _ _ u' v hc) (Core.pushF pushM pullM sym nest tsen trans u' c' hv))

/-- the clause behind, from the clause in front: `[[u b a] a a] ~ [[u a a] a c]` -/
theorem clause_behind {a b c w : Word} (h : K (tri b a (tri a a w)) (tri a a (tri a c w))) (u : Word) :
    K (tri (tri u b a) a a) (tri (tri u a a) a c) :=
  trans _ _ _ (Core.glue pushM pullM sym nest tsen trans u b a a a) (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans h u) (sym _ _ (Core.glue pushM pullM sym nest tsen trans u a a a c)))

/-- tied carriers carry one word to tied words -/
theorem carriers {s t a b c v w : Word} (e : K s t) (hs : K (tri s a v) (tri b s v)) (ht : K (tri t a w) (tri c t w)) :
    K b c :=
  Core.carry_to pushM pullM sym nest tsen trans (Core.carry_tie pushM pullM sym nest tsen trans e (Core.refl pushM pullM sym nest tsen trans a) (Core.refl pushM pullM sym nest tsen trans b) hs w) ht (Core.refl pushM pullM sym nest tsen trans a)

/-- far words: `s` carries `t` to `t'` and `d` to `f`, `t` carries `c` to `d`, and `t'` carries `c` to `f`; then `s`
passes `c` -/
theorem far {s t t' c d f u v w x : Word} (h1 : K (tri s t u) (tri t' s u)) (h2 : K (tri s d v) (tri f s v))
    (h3 : K (tri t c w) (tri d t w)) (h4 : K (tri t' c x) (tri f t' x)) (V : Word) :
    K (tri s c V) (tri c s V) :=
  Core.front pushM pullM sym nest tsen trans (w := t') (trans _ _ _ (sym _ _ (Core.every pushM pullM sym nest tsen trans h1 c)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans h3 s) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans h2 t)
    (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans h1 f) (sym _ _ (Core.every pushM pullM sym nest tsen trans h4 s)))))) V

/-- the bond at a far pair of a gluing, from four exchanges: the cube of `a` passes `c` -/
theorem bond {a b c d e f : Word} (h1 : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (h2 : K (tri f a (tri a a a)) (tri a a (tri a d a))) (h3 : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (h4 : K (tri f b (tri b b b)) (tri b b (tri b c b))) (V : Word) :
    K (tri (tri a a a) c V) (tri c (tri a a a) V) :=
  far pushM pullM sym nest tsen trans (Frame.cube_carry pushM pullM sym nest tsen trans h1 a) (Frame.of_exchange pushM pullM sym nest tsen trans h2 a) (Frame.of_exchange pushM pullM sym nest tsen trans h3 a) (Frame.of_exchange pushM pullM sym nest tsen trans h4 a) V

/-- the bond as a clause: `c a a a ~ a a a c` in front of every word -/
theorem bond_clause {a b c d e f : Word} (h1 : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (h2 : K (tri f a (tri a a a)) (tri a a (tri a d a))) (h3 : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (h4 : K (tri f b (tri b b b)) (tri b b (tri b c b))) (V : Word) :
    K (tri c a (tri a a V)) (tri a a (tri a c V)) := Frame.to_exchange pushM pullM sym nest tsen trans (bond pushM pullM sym nest tsen trans h1 h2 h3 h4 a) V

/-- the bond behind every word: `[[u c a] a a] ~ [[u a a] a c]`, the clause behind of `bond_clause` -/
theorem bond_behind {a b c d e f : Word} (h1 : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (h2 : K (tri f a (tri a a a)) (tri a a (tri a d a))) (h3 : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (h4 : K (tri f b (tri b b b)) (tri b b (tri b c b))) (u : Word) :
    K (tri (tri u c a) a a) (tri (tri u a a) a c) :=
  clause_behind pushM pullM sym nest tsen trans (bond_clause pushM pullM sym nest tsen trans h1 h2 h3 h4 a) u

/-- a clause at one TriStar carried to another along two ties of words -/
theorem clause_tie {p q r p' q' r' : Word} (hp : K p p') (hq : K q q') (hr : K r r')
    (e : K (tri p q (tri q q q)) (tri q q (tri q r q))) (V : Word) :
    K (tri p' q' (tri q' q' V)) (tri q' q' (tri q' r' V)) :=
  Frame.to_exchange pushM pullM sym nest tsen trans (Core.carry_tie pushM pullM sym nest tsen trans (cong pushM pullM sym nest tsen trans hq hq hq) hr hp (Frame.of_exchange pushM pullM sym nest tsen trans e q) V) V

/-- a tie of two letters gives the third: `p ~ q` gives `r ~ q` -/
theorem third {p q r : Word} (e : K (tri p q (tri q q q)) (tri q q (tri q r q))) (h : K p q) : K r q :=
  Core.carry_from pushM pullM sym nest tsen trans (Frame.of_exchange pushM pullM sym nest tsen trans e q) (Frame.own pushM pullM sym nest tsen trans q q) h

/-- a tie of two words whose cubes carry a word to two words ties these: at the powers `s` of `x` and `s'` of `y`, of one
odd exponent, the cube of `s` carries `y` to `z` and that of `s'` carries `y` to itself, so `z ~ y` -/
theorem powers {s s' a b c v w : Word} (h : K s s') (hs : K (tri (tri s s s) a v) (tri b (tri s s s) v))
    (hs' : K (tri (tri s' s' s') a w) (tri c (tri s' s' s') w)) : K b c := carriers pushM pullM sym nest tsen trans (cong pushM pullM sym nest tsen trans h h h) hs hs'

/-- a central row taken off a carrier -/
theorem unpast {m n t t' a b w : Word} (c : K (tri m n b) (tri b m n)) (e : K t' (tri m n t))
    (h : K (tri t' a w) (tri b t' w)) (V : Word) : K (tri t a V) (tri b t V) :=
  Core.pullF pushM pullM sym nest tsen trans (a := m) (b := n) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans m n t a V))
    (trans _ _ _ (Core.carry_tie pushM pullM sym nest tsen trans e (Core.refl pushM pullM sym nest tsen trans a) (Core.refl pushM pullM sym nest tsen trans b) h V) (trans _ _ _ (sym _ _ (nest b m n t V))
      (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans t V (sym _ _ c)) (Core.glue pushM pullM sym nest tsen trans m n b t V)))))

/-- one exchange at each pivot, not all of one sense: the laps of the two words of one sense are tied -/
theorem laps_mixed {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (e2 : K (tri p r (tri r r r)) (tri r r (tri r q r))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p)))
    (V : Word) : K (tri q q (tri q q (tri q q V))) (tri r r (tri r r (tri r r V))) :=
  have h3 := Frame.cube_carry pushM pullM sym nest tsen trans e2 q
  trans _ _ _ (Frame.six pushM pullM sym nest tsen trans q V) (trans _ _ _ (Frame.lap_third pushM pullM sym nest tsen trans (Frame.cube_carry pushM pullM sym nest tsen trans e1 q)
    (trans _ _ _ (sym _ _ (Frame.cube_carry pushM pullM sym nest tsen trans e3 q)) (sym _ _ h3)) h3 V) (sym _ _ (Frame.six pushM pullM sym nest tsen trans r V)))

/-- the step of two, read back: if the cube of `[q q s]` carries `r` to `p`, so does the cube of `s` -/
theorem power_back {p q r s w : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (e2 : K (tri r q (tri q q q)) (tri q q (tri q p q))) (hs : K (tri q q s) (tri s q q))
    (h : K (tri (tri (tri q q s) (tri q q s) (tri q q s)) r w) (tri p (tri (tri q q s) (tri q q s) (tri q q s)) w))
    (V : Word) : K (tri (tri s s s) r V) (tri p (tri s s s) V) :=
  unpast pushM pullM sym nest tsen trans (Frame.lap_pass pushM pullM sym nest tsen trans e1 e2) (trans _ _ _ (Frame.cube_row pushM pullM sym nest tsen trans hs) (Frame.six pushM pullM sym nest tsen trans q (tri s s s))) h V

end Rules
end Tristar3
