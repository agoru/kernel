module

prelude
public import Base6

/-! Collapse forms of derivations of an apartness (Metatheorem 6.5 of the article). Each rule for `#` there is the
contrapositive of a law. So a derivation of `u' # v'` from `u # v`, read backwards, is a derivation of `u ~ v` from
`u' ~ v'`, and one that starts at `T # F` ends in `T ~ F`. Each theorem here is one such derivation over the
eleven-law form: the symmetry of `#` (`asymm`), its transport along a tie on the left and on the right (`moveL`,
`moveR`), a word put in the middle, in front or behind (`pushM`, `pullFa`, `pullBa`), the conjugation by a cube
(`conj`), and the forms `apBF`, `apTB`, `apFT`, `apFB`, `apBT` and `sample5`. `sample5` is a collapse rule. The
premises of `apBF` and its four kin tie two letters, so those are derived rules. No relation beside `~` is declared, and
no theorem names an axiom. -/

@[expose] public section

namespace Tristar3
namespace ApartCollapse

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- `asymm` read backwards: `b ~ a` gives `a ~ b`, the meet at `c = a` (`turn` at `a ~ a`) -/
theorem asymm (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a b : Word} (h : K b a) : K a b :=
  meet a b a (Base6.refl meet nest pullF a) h
/-- `moveL` read backwards: with `a ~ a'`, `a' ~ b` gives `a ~ b` (`asymm`, then the meet at `a ~ a'`) -/
theorem moveL (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a a' b : Word} (k : K a a') (h : K a' b) : K a b :=
  meet a b a' k (asymm meet nest pullF h)
/-- `moveR` read backwards: with `b ~ b'`, `a ~ b'` gives `a ~ b` (the meet at `b ~ b'`, then `asymm`) -/
theorem moveR (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a b b' : Word} (k : K b b') (h : K a b') : K a b :=
  asymm meet nest pullF (meet b a b' k h)
/-- `pushM` read backwards: `[a u c] ~ [a v c]` gives `u ~ v` (carry inside `[a _ c]`, move along the two nestings,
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
/-- `pullFa` read backwards: `u ~ v` gives `[a b u] ~ [a b v]` (carry inside `[b _ a]`, then inside `[a _ a]`, move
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
/-- `pullBa` read backwards: `u ~ v` gives `[u b c] ~ [v b c]` (carry inside `[b _ b]`, then inside `[b _ c]`, move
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
/-- `conj` read backwards: if `[u q [q q w]] ~ [q q [q u' w]]` and `[v q [q q w]] ~ [q q [q v' w]]`, then
`u' ~ v'` gives `u ~ v` (carry inside `[q _ w]`, `pullFa` read backwards, move along the two ties, pull behind) -/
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

/-- `apBF` read backwards: `B ~ F` gives `T ~ F`, `conj` read backwards at the cube of `F` -/
theorem apBF (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (h : K B F) : K T F :=
  conj meet nest pullF pullB carry T F B F F F eTFB (Base6.refl meet nest pullF _) h
/-- `apTB` read backwards: `T ~ B` gives `T ~ F`, at the cube of `T` -/
theorem apTB (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (h : K T B) : K T F :=
  conj meet nest pullF pullB carry T F T B T T (Base6.refl meet nest pullF _) eFTB h
/-- `apFT` read backwards: `F ~ T` gives `T ~ F`, at the cube of `B`, by its two exchanges -/
theorem apFT (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (h : K F T) : K T F :=
  conj meet nest pullF pullB carry T F F T B B eTBF eFBT h
/-- `apFB` read backwards: `F ~ B` gives `B ~ F` across the cube of `T`, then `apBF` read backwards -/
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
/-- `apBT` read backwards: `B ~ T` gives `B ~ F` across the cube of `B`, then `apBF` read backwards -/
theorem apBT (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (h : K B T) : K T F :=
  apBF eTFB meet nest pullF pullB carry
    (conj meet nest pullF pullB carry B F B T B B (Base6.refl meet nest pullF _) eFBT h)
/-- `sample5` read backwards: `T B B B B ~ B B B T B` gives `T ~ F` (move the left side along the line
`T B^3 B ~ B^3 F B`, pull in front, `pushM` read backwards, `asymm` read backwards) -/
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
