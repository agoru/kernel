module

public import MetaPerm

/-! # Metatheorems: the models of 882 elements, where the mirror at a premise fails

**A metatheorem**. Two permutation models of the eleven lines (`MetaPerm`), on fourteen points, read with Lean's core
library: statements about the rules, never a step of a derivation (the header of `MetaLines`).

The first model, `A`, reads the three letters as the permutations `x7F`, `x7B`, `x7T` of the points `0, ..., 13`,
written by their cycles; the group they generate has 882 elements, a quotient of the group of the six exchanges with
the sixth powers trivial (computed). The second, `B`, reads every
letter inverted, so every word as the inverse of the same word read backwards. Both hold the eleven lines
(`m882a_lines`, `m882b_lines`: the six exchanges decided at the fourteen points) and keep the three letters apart
(`m882a_apart`, `m882b_apart`).

The pair of length five, `u5 = x x x x y` and `v5 = y z x x z`, with the article's `x y z` the letters `T F B`, and
its reversal, `u5r = y x x x x` and `v5r = z x x z y`:
- in `A`, `u5` and `v5` are apart and `u5r` and `v5r` are tied; in `B` the reverse (`m882a_pair`, `m882b_pair`);
- in `A`, the images under `s5`, each letter written as its fifth power (`Tm.s5`), of `u5` and `v5` are tied and those
  of `u5r` and `v5r` apart; in `B` the reverse (`m882a_s5`, `m882b_s5`).

So the mirror at a premise, `u ~ v` gives the reversal `ū ~ v̄`, is no derived rule at this pair in either direction,
and neither is the pull, `s5(p) ~ s5(q)` gives `p ~ q` (`m882a_mirror5`, `m882b_mirror5`, `m882a_pull5`,
`m882b_pull5`, each the empty case of the next). And at every odd length from five: for every string `r` of even
length, written as pairs of letters (`pre r w` puts `r` in front of `w`, `post w r` puts the reversal of `r` behind
it), the pair `r u, r v` and its reversal `ū r̄, v̄ r̄` behave as `u, v` and `ū, v̄`, as the pair `s5(r p), s5(r q)` and
`r p, r q` behave as `s5(p), s5(q)` and `p, q` (`m882a_mirror`, `m882b_mirror`, `m882a_pull`, `m882b_pull`). The step
is two moves: the tie carried by the two places in front (`ptie_front`, `ptie_pre`, `ptie_s5pre`), and a cancellation,
read in every model of the lines (`peel_pre` by `pullF`, `peel_post` by `pullB`).

Each says that no derived rule takes a family of ties to a tie, a statement about every derivation over the lines
(`MetaLines`).
-/

@[expose] public section

namespace Tristar3.Meta

/-- the reversal of the letters of `pre` behind a word: `w` and `[(p₁, q₁), (p₂, q₂), …]` give
`[[[w … q₂ p₂] q₁ p₁]`, the string `w … q₂ p₂ q₁ p₁` -/
def post (w : Tm) : List (L3 × L3) → Tm
  | [] => w
  | (p, q) :: l => .tri (post w l) q.tm p.tm

/-- `x x x x y` -/
def u5 : Tm := w5 .T .T .T .T .F
/-- `y z x x z` -/
def v5 : Tm := w5 .F .B .T .T .B
/-- `y x x x x`, the reversal of `u5` -/
def u5r : Tm := w5 .F .T .T .T .T
/-- `z x x z y`, the reversal of `v5` -/
def v5r : Tm := w5 .B .T .T .B .F

/-- the letter `y` of the first model, by its cycles on the points `0, ..., 13` -/
def x7F : Perm 14 := Perm.ofCycles 14 [[0, 10, 2, 7, 6, 8], [1, 12, 4, 11, 3, 9], [5, 13]]
  (by decide) (by decide) (by decide) (by decide)
/-- the letter `z` of the first model -/
def x7B : Perm 14 := Perm.ofCycles 14 [[0, 12, 4, 9, 5, 10], [1, 13, 6, 11, 2, 7], [3, 8]]
  (by decide) (by decide) (by decide) (by decide)
/-- the letter `x` of the first model -/
def x7T : Perm 14 := Perm.ofCycles 14 [[0, 11, 5, 10, 1, 8], [2, 12], [3, 9, 4, 13, 6, 7]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letters of the first model -/
def a7F : PE 14 := pl x7F
def a7B : PE 14 := pl x7B
def a7T : PE 14 := pl x7T
/-- the letters of the second model: those of the first, inverted -/
def b7F : PE 14 := pl x7F.inv
def b7B : PE 14 := pl x7B.inv
def b7T : PE 14 := pl x7T.inv

/-- a word read in the first model, its word variables at `x` -/
abbrev ea (t : Tm) : PE 14 := t.ev ptri a7F a7B a7T (fun _ => a7T)
/-- a word read in the second model, its word variables at `x` -/
abbrev eb (t : Tm) : PE 14 := t.ev ptri b7F b7B b7T (fun _ => b7T)

/-- the first model holds the eleven lines -/
theorem m882a_lines : Lines (@ptri 14) a7F a7B a7T ptie :=
  perm_lines a7F a7B a7T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- the second model holds the eleven lines -/
theorem m882b_lines : Lines (@ptri 14) b7F b7B b7T ptie :=
  perm_lines b7F b7B b7T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- the first model keeps the three letters apart -/
theorem m882a_apart : (ptie a7F a7B → False) ∧ (ptie a7F a7T → False) ∧ (ptie a7B a7T → False) := by decide

/-- the second model keeps the three letters apart -/
theorem m882b_apart : (ptie b7F b7B → False) ∧ (ptie b7F b7T → False) ∧ (ptie b7B b7T → False) := by decide

/-- in the first model `x x x x y` and `y z x x z` are apart, and their reversals `y x x x x` and `z x x z y` tied -/
theorem m882a_pair : (ptie (ea u5) (ea v5) → False) ∧ ptie (ea u5r) (ea v5r) := by decide

/-- in the second model `x x x x y` and `y z x x z` are tied, and their reversals apart -/
theorem m882b_pair : ptie (eb u5) (eb v5) ∧ (ptie (eb u5r) (eb v5r) → False) := by decide

/-- in the first model the images under `s5` of `x x x x y` and `y z x x z` are tied, and those of their reversals
apart -/
theorem m882a_s5 : ptie (ea u5.s5) (ea v5.s5) ∧ (ptie (ea u5r.s5) (ea v5r.s5) → False) := by decide

/-- in the second model the images under `s5` of `x x x x y` and `y z x x z` are apart, and those of their reversals
tied -/
theorem m882b_s5 : (ptie (eb u5.s5) (eb v5.s5) → False) ∧ ptie (eb u5r.s5) (eb v5r.s5) := by decide

/-- in a permutation model a tie is carried by every string of even length in front -/
theorem ptie_pre {n : Nat} (F B T : PE n) (ρ : Nat → PE n) (u v : Tm)
    (h : ptie (u.ev ptri F B T ρ) (v.ev ptri F B T ρ)) :
    ∀ r : List (L3 × L3), ptie ((pre r u).ev ptri F B T ρ) ((pre r v).ev ptri F B T ρ)
  | [] => h
  | (_, _) :: r => ptie_front _ _ _ _ (ptie_pre F B T ρ u v h r)

/-- in a permutation model a tie of two images under `s5` is carried by the image of every string of even length in
front -/
theorem ptie_s5pre {n : Nat} (F B T : PE n) (ρ : Nat → PE n) (u v : Tm)
    (h : ptie (u.s5.ev ptri F B T ρ) (v.s5.ev ptri F B T ρ)) :
    ∀ r : List (L3 × L3), ptie ((pre r u).s5.ev ptri F B T ρ) ((pre r v).s5.ev ptri F B T ρ)
  | [] => h
  | (_, _) :: r => ptie_front _ _ _ _ (ptie_s5pre F B T ρ u v h r)

/-- in every model of the lines, a tie that fails fails with every string of even length in front (by `pullF`) -/
theorem peel_pre {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
    (hl : Lines tri F B T K) (ρ : Nat → Word) (u v : Tm) (hf : K (u.ev tri F B T ρ) (v.ev tri F B T ρ) → False) :
    ∀ r : List (L3 × L3), K ((pre r u).ev tri F B T ρ) ((pre r v).ev tri F B T ρ) → False
  | [] => hf
  | (_, _) :: r => fun h => peel_pre hl ρ u v hf r (hl.pullF _ _ _ _ h)

/-- in every model of the lines, a tie that fails fails with every string of even length behind (by `pullB`) -/
theorem peel_post {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
    (hl : Lines tri F B T K) (ρ : Nat → Word) (u v : Tm) (hf : K (u.ev tri F B T ρ) (v.ev tri F B T ρ) → False) :
    ∀ r : List (L3 × L3), K ((post u r).ev tri F B T ρ) ((post v r).ev tri F B T ρ) → False
  | [] => hf
  | (_, _) :: r => fun h => peel_post hl ρ u v hf r (hl.pullB _ _ _ _ h)

/-- the mirror at a premise fails at every odd length from five, in the first model: no derived rule takes
`r y x x x x ~ r z x x z y` to its reversal `x x x x y r̄ ~ y z x x z r̄` -/
theorem m882a_mirror (r : List (L3 × L3)) :
    Implies (Pair (pre r u5r) (pre r v5r)) (post u5 r) (post v5 r) → False :=
  not_implies m882a_lines
    (fun s t hst ρ => by
      rw [hst.1, hst.2]
      exact ptie_pre a7F a7B a7T ρ u5r v5r m882a_pair.2 r)
    (fun _ => a7T) (peel_post m882a_lines (fun _ => a7T) u5 v5 m882a_pair.1 r)

/-- the mirror at a premise fails at every odd length from five, in the second model, in the other direction: no
derived rule takes `r x x x x y ~ r y z x x z` to its reversal `y x x x x r̄ ~ z x x z y r̄` -/
theorem m882b_mirror (r : List (L3 × L3)) :
    Implies (Pair (pre r u5) (pre r v5)) (post u5r r) (post v5r r) → False :=
  not_implies m882b_lines
    (fun s t hst ρ => by
      rw [hst.1, hst.2]
      exact ptie_pre b7F b7B b7T ρ u5 v5 m882b_pair.1 r)
    (fun _ => b7T) (peel_post m882b_lines (fun _ => b7T) u5r v5r m882b_pair.2 r)

/-- the pull fails at every odd length from five, in the first model: no derived rule takes
`s5(r x x x x y) ~ s5(r y z x x z)` to `r x x x x y ~ r y z x x z` -/
theorem m882a_pull (r : List (L3 × L3)) :
    Implies (Pair (pre r u5).s5 (pre r v5).s5) (pre r u5) (pre r v5) → False :=
  not_implies m882a_lines
    (fun s t hst ρ => by
      rw [hst.1, hst.2]
      exact ptie_s5pre a7F a7B a7T ρ u5 v5 m882a_s5.1 r)
    (fun _ => a7T) (peel_pre m882a_lines (fun _ => a7T) u5 v5 m882a_pair.1 r)

/-- the pull fails at every odd length from five, in the second model: no derived rule takes
`s5(r y x x x x) ~ s5(r z x x z y)` to `r y x x x x ~ r z x x z y` -/
theorem m882b_pull (r : List (L3 × L3)) :
    Implies (Pair (pre r u5r).s5 (pre r v5r).s5) (pre r u5r) (pre r v5r) → False :=
  not_implies m882b_lines
    (fun s t hst ρ => by
      rw [hst.1, hst.2]
      exact ptie_s5pre b7F b7B b7T ρ u5r v5r m882b_s5.2 r)
    (fun _ => b7T) (peel_pre m882b_lines (fun _ => b7T) u5r v5r m882b_pair.2 r)

/-- at length five, in the first model: no derived rule takes `y x x x x ~ z x x z y` to `x x x x y ~ y z x x z` -/
theorem m882a_mirror5 : Implies (Pair u5r v5r) u5 v5 → False := m882a_mirror []

/-- at length five, in the second model: no derived rule takes `x x x x y ~ y z x x z` to `y x x x x ~ z x x z y` -/
theorem m882b_mirror5 : Implies (Pair u5 v5) u5r v5r → False := m882b_mirror []

/-- at length five, in the first model: no derived rule takes `s5(x x x x y) ~ s5(y z x x z)` to
`x x x x y ~ y z x x z` -/
theorem m882a_pull5 : Implies (Pair u5.s5 v5.s5) u5 v5 → False := m882a_pull []

/-- at length five, in the second model: no derived rule takes `s5(y x x x x) ~ s5(z x x z y)` to
`y x x x x ~ z x x z y` -/
theorem m882b_pull5 : Implies (Pair u5r.s5 v5r.s5) u5r v5r → False := m882b_pull []

#print axioms m882a_lines
#print axioms m882b_lines
#print axioms m882a_apart
#print axioms m882b_apart
#print axioms m882a_pair
#print axioms m882b_pair
#print axioms m882a_s5
#print axioms m882b_s5
#print axioms ptie_pre
#print axioms ptie_s5pre
#print axioms peel_pre
#print axioms peel_post
#print axioms m882a_mirror
#print axioms m882b_mirror
#print axioms m882a_pull
#print axioms m882b_pull
#print axioms m882a_mirror5
#print axioms m882b_mirror5
#print axioms m882a_pull5
#print axioms m882b_pull5

end Tristar3.Meta
