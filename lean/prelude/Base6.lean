module

prelude

/-! The rules that the carry in the middle place (`c2` here, the prelude's `carry`), the two pulls, the meet and
the nest give: reflexivity, symmetry and transitivity of the tie, the nesting moved to the third place (`n23`), the
glue `[[a b c] d e] ~ [a b [c d e]]` (`glue_of`), the carry at the third and at the first place (`c3_of`, `c1_of`),
and the exchange at every word from its closed tie at the pivot (`exch_of`): a tie of two words of four letters in
front of one word holds behind every word (`back4_of`) and so in front of every word (`front4_of`). The glue moves
the square of a cube in front of a word and behind it: `[[a a a] [a a a] W] ~ [a a [a a [a a W]]]` (`front_cubes`)
and `[W [a a a] [a a a]] ~ [[[W a a] a a] a a]` (`back_cubes`). Each a theorem over the lines it names, with no
axiom. -/

@[expose] public section

namespace Tristar3
namespace Base6

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- reflexivity, letter-free: the nest met with itself, pulled along `[u u u]` and `u` -/
theorem refl (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (u : Word) : K u u :=
  pullF (tri u u u) u u u (meet _ _ _ (nest u u u u u) (nest u u u u u))
theorem symm (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a b : Word} (h : K a b) : K b a :=
  meet b a b (refl meet nest pullF b) h
theorem trans (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a b c : Word} (h1 : K a b) (h2 : K b c) :
    K a c :=
  meet a c b h1 (symm meet nest pullF h2)
/-- the middle nesting moved to the third place: `[[a [b c d] e] a a]` and `[[a b [c d e]] a a]` nest to the same
word `[a [b [c d e] a] a]` (the second nest in the middle place); pull `a a` behind -/
theorem n23 (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a b c d e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  pullB a a _ _ (trans meet nest pullF
    (trans meet nest pullF (nest a (tri b c d) e a a) (c2 _ _ a a (nest b c d e a)))
    (symm meet nest pullF (nest a b (tri c d e) a a)))
/-- the glue: the nest, then the middle nesting moved to the third place -/
theorem glue_of (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a b c d e : Word) :
    K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  trans meet nest pullF (nest a b c d e) (n23 c2 pullF pullB meet nest a b c d e)
/-- the carry at the third place: `[[a b u] a a] ~ [a [b u a] a]`, the middle carry twice, the nest back, pull `a a`
behind -/
theorem c3_of (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (u v a b : Word) (h : K u v) :
    K (tri a b u) (tri a b v) :=
  pullB a a _ _ (trans meet nest pullF (nest a b u a a)
    (trans meet nest pullF (c2 _ _ a a (c2 _ _ b a h)) (symm meet nest pullF (nest a b v a a))))
/-- the carry at the first place: `[b b [u b c]] ~ [b [b u b] c]`, the middle carry twice, back, pull `b b` in
front -/
theorem c1_of (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (u v b c : Word) (h : K u v) :
    K (tri u b c) (tri v b c) :=
  pullF b b _ _ (trans meet nest pullF (symm meet nest pullF (n23 c2 pullF pullB meet nest b b u b c))
    (trans meet nest pullF (c2 _ _ b c (c2 _ _ b b h)) (n23 c2 pullF pullB meet nest b b v b c)))

/-- a tie of two rows of four in front of a word `t`, moved behind every word `u`: each side glued behind `[t t]`, the
tie carried in the middle, pulled behind along `t t` -/
theorem back4_of (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (p1 p2 p3 p4 r1 r2 r3 r4 t : Word) (h : K (tri p1 p2 (tri p3 p4 t)) (tri r1 r2 (tri r3 r4 t))) (u : Word) :
    K (tri (tri u p1 p2) p3 p4) (tri (tri u r1 r2) r3 r4) :=
  pullB t t _ _ (trans meet nest pullF (trans meet nest pullF (trans meet nest pullF (trans meet nest pullF (c1_of c2 pullF pullB meet nest _ _ t t (glue_of c2 pullF pullB meet nest u p1 p2 p3 p4)) (glue_of c2 pullF pullB meet nest u p1 (tri p2 p3 p4) t t)) (c3_of c2 pullF pullB meet nest _ _ u p1 (glue_of c2 pullF pullB meet nest p2 p3 p4 t t))) (symm meet nest pullF (trans meet nest pullF (n23 c2 pullF pullB meet nest u p1 p2 (tri p3 p4 t) t) (c3_of c2 pullF pullB meet nest _ _ u p1 (n23 c2 pullF pullB meet nest p2 p3 p4 t t))))) (trans meet nest pullF (c2 _ _ u t h) (trans meet nest pullF (trans meet nest pullF (n23 c2 pullF pullB meet nest u r1 r2 (tri r3 r4 t) t) (c3_of c2 pullF pullB meet nest _ _ u r1 (n23 c2 pullF pullB meet nest r2 r3 r4 t t))) (symm meet nest pullF (trans meet nest pullF (trans meet nest pullF (c1_of c2 pullF pullB meet nest _ _ t t (glue_of c2 pullF pullB meet nest u r1 r2 r3 r4)) (glue_of c2 pullF pullB meet nest u r1 (tri r2 r3 r4) t t)) (c3_of c2 pullF pullB meet nest _ _ u r1 (glue_of c2 pullF pullB meet nest r2 r3 r4 t t)))))))
/-- the same tie in front of every word `w`: the tie behind `t`, carried in the middle in front of `w`, pulled in
front along `t t` -/
theorem front4_of (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (p1 p2 p3 p4 r1 r2 r3 r4 t : Word) (h : K (tri p1 p2 (tri p3 p4 t)) (tri r1 r2 (tri r3 r4 t))) (w : Word) :
    K (tri p1 p2 (tri p3 p4 w)) (tri r1 r2 (tri r3 r4 w)) :=
  pullF t t _ _ (trans meet nest pullF (symm meet nest pullF (trans meet nest pullF (c2 _ _ t w (glue_of c2 pullF pullB meet nest t p1 p2 p3 p4)) (trans meet nest pullF (n23 c2 pullF pullB meet nest t t p1 (tri p2 p3 p4) w) (c3_of c2 pullF pullB meet nest _ _ t t (n23 c2 pullF pullB meet nest p1 p2 p3 p4 w))))) (trans meet nest pullF (c2 _ _ t w (back4_of c2 pullF pullB meet nest p1 p2 p3 p4 r1 r2 r3 r4 t h t)) (trans meet nest pullF (c2 _ _ t w (glue_of c2 pullF pullB meet nest t r1 r2 r3 r4)) (trans meet nest pullF (n23 c2 pullF pullB meet nest t t r1 (tri r2 r3 r4) w) (c3_of c2 pullF pullB meet nest _ _ t t (n23 c2 pullF pullB meet nest r1 r2 r3 r4 w))))))
/-- the exchange at every word from its closed tie at the pivot: `[p q [q q q]] ~ [q q [q r q]]` gives
`[p q [q q w]] ~ [q q [q r w]]` for every `w` (the tie in front of the pivot `q`, moved in front of `w`). The tie is
the exchange at `w = q`, so the two are equivalent over the five lines named. -/
theorem exch_of (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p q r : Word} (h : K (tri p q (tri q q q)) (tri q q (tri q r q))) :
    ∀ w : Word, K (tri p q (tri q q w)) (tri q q (tri q r w)) :=
  front4_of c2 pullF pullB meet nest p q q q q q q r q h

/-- the glue moves `[[a a a] [a a a] W] ~ [a a [a a [a a W]]]` -/
theorem front_cubes (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a W : Word) :
    K (tri (tri a a a) (tri a a a) W) (tri a a (tri a a (tri a a W))) :=
  Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a a a (tri a a a) W)
    (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.n23 carry pullF pullB meet nest a a a a W))
/-- the glue moves `[W [a a a] [a a a]] ~ [[[W a a] a a] a a]` -/
theorem back_cubes (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a W : Word) :
    K (tri W (tri a a a) (tri a a a)) (tri (tri (tri W a a) a a) a a) :=
  Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest W a a a (tri a a a))
    (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest W a a a (tri a a a)))
      (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri W a a) a a a a)))

end Base6
end Tristar3
