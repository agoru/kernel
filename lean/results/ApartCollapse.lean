module

prelude
public import Base6

/-! Each derivation of `Apart.lean` taken back, step by step, into a derivation of ties: the duality of the apartness
and the collapse, at every derivation that file writes. A line of `Ap` is the dual of a line of the prelude, and taken
back it is that line: `pushF` gives `pullF`, `pushB` gives `pullB`, `pullM` gives `carry`, and `turn` (`a # b` and
`a ~ c` give `b # c`) gives `meet` at the same `a ~ c` (`b ~ c` gives `a ~ b`). A derivation of `u' # v'` from `u # v`
taken back is a derivation of `u ~ v` from `u' ~ v'`, its steps those of the `Ap` derivation in the opposite order,
each replaced by the line it is dual to, at the same words; the seed `T # F` taken back is the conclusion `T ~ F`.
So each theorem here has the name of the theorem of `Apart.lean` it takes back, and its proof is that theorem's proof
read from its last step to its first: the rules `asymm`, `moveL`, `moveR`, `pushM`, `pullFa`, `pullBa` and `conj`, and
the collapse forms `apBF`, `apTB`, `apFT`, `apFB`, `apBT` and `sample5`, each from a tie of the pair that `Apart.lean`
keeps apart, `T B B B B ~ B B B T B` for `sample5`, to `T ~ F`. Over the eleven lines, which name
no `Ap`: no `Ap` is declared here, and none is needed. All derived rules, a tie as a binder, not chains: `sample5`
is a collapse rule (no binder ties two letters, the conclusion does), and `apBF` and its four kin, whose
binders tie two letters, are derived rules only. That every derivation of the `Ap` lines taken back so is a collapse form is a statement
about all derivations at once, a metatheorem, not made here; each derivation written in `Apart.lean` is. Each a
theorem over the lines it names (no axiom). -/

@[expose] public section

namespace Tristar3
namespace ApartCollapse

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- `Apart.asymm` taken back: `b ~ a` gives `a ~ b`, the meet at `c = a` (`turn` at `a ~ a`) -/
theorem asymm (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a b : Word} (h : K b a) : K a b :=
  meet a b a (Base6.refl meet nest pullF a) h
/-- `Apart.moveL` taken back: with `a ~ a'`, `a' ~ b` gives `a ~ b` (`asymm`, then the meet at `a ~ a'`) -/
theorem moveL (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a a' b : Word} (k : K a a') (h : K a' b) : K a b :=
  meet a b a' k (asymm meet nest pullF h)
/-- `Apart.moveR` taken back: with `b ~ b'`, `a ~ b'` gives `a ~ b` (the meet at `b ~ b'`, then `asymm`) -/
theorem moveR (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a b b' : Word} (k : K b b') (h : K a b') : K a b :=
  asymm meet nest pullF (meet b a b' k h)
/-- `Apart.pushM` taken back: `[a u c] ~ [a v c]` gives `u ~ v` (carry inside `[a _ c]`, move along the two nestings,
pull behind, pull in front) -/
theorem pushM (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (u v a c : Word)
    (h : K (tri a u c) (tri a v c)) : K u v :=
  pullF a a u v (pullB c c (tri a a u) (tri a a v)
    (moveL meet nest pullF (nest a a u c c)
      (moveR meet nest pullF (nest a a v c c) (carry (tri a u c) (tri a v c) a c h))))
/-- `Apart.pullFa` taken back: `u ~ v` gives `[a b u] ~ [a b v]` (carry inside `[b _ a]`, then inside `[a _ a]`, move
along the two nestings, pull behind) -/
theorem pullFa (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (a b u v : Word) (h : K u v) :
    K (tri a b u) (tri a b v) :=
  pullB a a (tri a b u) (tri a b v)
    (moveL meet nest pullF (nest a b u a a)
      (moveR meet nest pullF (nest a b v a a) (carry (tri b u a) (tri b v a) a a (carry u v b a h))))
/-- `Apart.pullBa` taken back: `u ~ v` gives `[u b c] ~ [v b c]` (carry inside `[b _ b]`, then inside `[b _ c]`, move
along the two regroupings, pull in front) -/
theorem pullBa (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (b c u v : Word) (h : K u v) :
    K (tri u b c) (tri v b c) :=
  pullF b b (tri u b c) (tri v b c)
    (moveL meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest b b u b c))
      (moveR meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest b b v b c))
        (carry (tri b u b) (tri b v b) b c (carry u v b b h))))
/-- `Apart.conj` taken back: if `[u q [q q w]] ~ [q q [q u' w]]` and `[v q [q q w]] ~ [q q [q v' w]]`, then
`u' ~ v'` gives `u ~ v` (carry inside `[q _ w]`, `pullFa` taken back, move along the two ties, pull behind) -/
theorem conj (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (u v u' v' q w : Word)
    (ku : K (tri u q (tri q q w)) (tri q q (tri q u' w)))
    (kv : K (tri v q (tri q q w)) (tri q q (tri q v' w))) (h : K u' v') : K u v :=
  pullB q (tri q q w) u v
    (moveL meet nest pullF ku
      (moveR meet nest pullF kv
        (pullFa meet nest pullF pullB carry q q (tri q u' w) (tri q v' w) (carry u' v' q w h))))

section Letters
variable {F B T : Word}

/-- `Apart.apBF` taken back: `B ~ F` gives `T ~ F`, `conj` taken back at the cube of `F` -/
theorem apBF (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (h : K B F) : K T F :=
  conj meet nest pullF pullB carry T F B F F F eTFB (Base6.refl meet nest pullF _) h
/-- `Apart.apTB` taken back: `T ~ B` gives `T ~ F`, at the cube of `T` -/
theorem apTB (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (h : K T B) : K T F :=
  conj meet nest pullF pullB carry T F T B T T (Base6.refl meet nest pullF _) eFTB h
/-- `Apart.apFT` taken back: `F ~ T` gives `T ~ F`, at the cube of `B`, by its two exchanges -/
theorem apFT (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (h : K F T) : K T F :=
  conj meet nest pullF pullB carry T F F T B B eTBF eFBT h
/-- `Apart.apFB` taken back: `F ~ B` gives `B ~ F` across the cube of `T`, then `apBF` taken back -/
theorem apFB (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (h : K F B) : K T F :=
  apBF eTFB meet nest pullF pullB carry
    (conj meet nest pullF pullB carry B F F B T T eBTF eFTB h)
/-- `Apart.apBT` taken back: `B ~ T` gives `B ~ F` across the cube of `B`, then `apBF` taken back -/
theorem apBT (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (h : K B T) : K T F :=
  apBF eTFB meet nest pullF pullB carry
    (conj meet nest pullF pullB carry B F B T B B (Base6.refl meet nest pullF _) eFBT h)
/-- `Apart.sample5` taken back: `T B B B B ~ B B B T B` gives `T ~ F` (move the left side along the line
`T B^3 B ~ B^3 F B`, pull in front, `pushM` taken back, `asymm` taken back) -/
theorem sample5 (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (h : K (tri T B (tri B B B)) (tri B B (tri B T B))) : K T F :=
  asymm meet nest pullF
    (pushM meet nest pullF pullB carry F T B B
      (pullF B B (tri B F B) (tri B T B)
        (moveL meet nest pullF (Base6.symm meet nest pullF eTBF) h)))

end Letters
end ApartCollapse
end Tristar3

#print axioms Tristar3.ApartCollapse.asymm
#print axioms Tristar3.ApartCollapse.moveL
#print axioms Tristar3.ApartCollapse.moveR
#print axioms Tristar3.ApartCollapse.pushM
#print axioms Tristar3.ApartCollapse.pullFa
#print axioms Tristar3.ApartCollapse.pullBa
#print axioms Tristar3.ApartCollapse.conj
#print axioms Tristar3.ApartCollapse.apBF
#print axioms Tristar3.ApartCollapse.apTB
#print axioms Tristar3.ApartCollapse.apFT
#print axioms Tristar3.ApartCollapse.apFB
#print axioms Tristar3.ApartCollapse.apBT
#print axioms Tristar3.ApartCollapse.sample5
