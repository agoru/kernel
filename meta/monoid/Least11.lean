module

public import Q6Free

/-!
# Bridge: the least relation that holds the eleven lines, the prelude's laws in an eleven-law form, and the monoid `Q6`

**A bridge**: this file is not a kernel file. The eleven lines are the laws of the prelude in the form that writes
compatibility in the middle place, cancellation in the two outer places, the meet of two ties, one link of
associativity and the six cube clauses; `Least12` proves that they and the twelve of the prelude have one least
relation. This file names it at the eleven: `Least11 F B T u v`, which holds when every relation `K` on words that
holds the eleven lines at the letters `F`, `B`, `T` ties `u` and `v`. It is the least such relation, so the words it
ties are those that the eleven rules derive. Each hypothesis of `Least11` is the line of that name, word for word,
with the act of the words for `tri`. As in `Least3` and `Q6Free`, a statement that takes `Least11` as a premise and
concludes something else about the words is the model's, not the kernel's.

* `l11_carry` to `l11_nest`: the eleven lines, read at `Least11`.
* `l11_refl` to `l11_exch`: the rules that the lines give, read at `Least11`, each by its derivation over the lines:
  reflexivity, symmetry and transitivity; the nesting moved to the third place; the carry at the third and at the
  first place, and in the three places at once; and the exchange in front of every word, from its tie at the pivot.
* `least11_of_least`: `Least11` holds the twenty-one rules of the cube law, so it ties what `Least` ties.
* `q6_ev11`: words tied by `Least11` at the letters have strings equal in `Q6`: `Q6` holds the eleven lines.
* `q6_free11`: **`Least11` at the letters ties exactly the words whose strings are equal in `Q6`**, so the eleven rules
  derive exactly the equalities of `Q6` between words; and it ties what `Least` ties (`least11_iff_least`).
* `l11_apart_*`: no two letters are tied.
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## The least relation -/

/-- the least relation on words that holds the eleven lines (the prelude's laws in an eleven-law form) at the letters
`F`, `B`, `T`: `K u v` for every relation `K` that holds them -/
def Least11 (F B T : Word) (u v : Word) : Prop :=
  ∀ (K : Word → Word → Prop),
    (∀ u v a c : Word, K u v → K (Word.tri a u c) (Word.tri a v c)) →
    (∀ a b u v : Word, K (Word.tri a b u) (Word.tri a b v) → K u v) →
    (∀ a b u v : Word, K (Word.tri u a b) (Word.tri v a b) → K u v) →
    (K (Word.tri B T (Word.tri T T T)) (Word.tri T T (Word.tri T F T))) →
    (K (Word.tri F T (Word.tri T T T)) (Word.tri T T (Word.tri T B T))) →
    (K (Word.tri T F (Word.tri F F F)) (Word.tri F F (Word.tri F B F))) →
    (K (Word.tri B F (Word.tri F F F)) (Word.tri F F (Word.tri F T F))) →
    (K (Word.tri T B (Word.tri B B B)) (Word.tri B B (Word.tri B F B))) →
    (K (Word.tri F B (Word.tri B B B)) (Word.tri B B (Word.tri B T B))) →
    (∀ a b c : Word, K a c → K b c → K a b) →
    (∀ a b l d e : Word, K (Word.tri (Word.tri a b l) d e) (Word.tri a (Word.tri b l d) e)) →
    K u v

/-! ## The eleven lines, read at `Least11` -/

section
variable {F B T : Word}

theorem l11_carry {u v : Word} (a c : Word) (h : Least11 F B T u v) :
    Least11 F B T (Word.tri a u c) (Word.tri a v c) :=
  fun _ carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest =>
    carry _ _ _ _ (h _ carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)

theorem l11_pullF {a b u v : Word} (h : Least11 F B T (Word.tri a b u) (Word.tri a b v)) : Least11 F B T u v :=
  fun _ carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest =>
    pullF _ _ _ _ (h _ carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)

theorem l11_pullB {a b u v : Word} (h : Least11 F B T (Word.tri u a b) (Word.tri v a b)) : Least11 F B T u v :=
  fun _ carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest =>
    pullB _ _ _ _ (h _ carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)

theorem l11_eBTF : Least11 F B T (Word.tri B T (Word.tri T T T)) (Word.tri T T (Word.tri T F T)) :=
  fun _ _ _ _ eBTF _ _ _ _ _ _ _ => eBTF

theorem l11_eFTB : Least11 F B T (Word.tri F T (Word.tri T T T)) (Word.tri T T (Word.tri T B T)) :=
  fun _ _ _ _ _ eFTB _ _ _ _ _ _ => eFTB

theorem l11_eTFB : Least11 F B T (Word.tri T F (Word.tri F F F)) (Word.tri F F (Word.tri F B F)) :=
  fun _ _ _ _ _ _ eTFB _ _ _ _ _ => eTFB

theorem l11_eBFT : Least11 F B T (Word.tri B F (Word.tri F F F)) (Word.tri F F (Word.tri F T F)) :=
  fun _ _ _ _ _ _ _ eBFT _ _ _ _ => eBFT

theorem l11_eTBF : Least11 F B T (Word.tri T B (Word.tri B B B)) (Word.tri B B (Word.tri B F B)) :=
  fun _ _ _ _ _ _ _ _ eTBF _ _ _ => eTBF

theorem l11_eFBT : Least11 F B T (Word.tri F B (Word.tri B B B)) (Word.tri B B (Word.tri B T B)) :=
  fun _ _ _ _ _ _ _ _ _ eFBT _ _ => eFBT

theorem l11_meet {a b c : Word} (h : Least11 F B T a c) (k : Least11 F B T b c) : Least11 F B T a b :=
  fun _ carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest =>
    meet _ _ _ (h _ carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)
      (k _ carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)

theorem l11_nest (a b l d e : Word) :
    Least11 F B T (Word.tri (Word.tri a b l) d e) (Word.tri a (Word.tri b l d) e) :=
  fun _ _ _ _ _ _ _ _ _ _ _ nest => nest a b l d e

/-! ## What the lines give, read at `Least11` -/

theorem l11_refl (u : Word) : Least11 F B T u u :=
  l11_pullF (a := Word.tri u u u) (b := u) (l11_meet (l11_nest u u u u u) (l11_nest u u u u u))

theorem l11_symm {a b : Word} (h : Least11 F B T a b) : Least11 F B T b a := l11_meet (l11_refl b) h

theorem l11_trans {a b c : Word} (h : Least11 F B T a b) (k : Least11 F B T b c) : Least11 F B T a c :=
  l11_meet h (l11_symm k)

/-- the middle nesting moved to the third place -/
theorem l11_n23 (a b c d e : Word) :
    Least11 F B T (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  l11_pullB (a := a) (b := a) (l11_trans
    (l11_trans (l11_nest a (Word.tri b c d) e a a) (l11_carry a a (l11_nest b c d e a)))
    (l11_symm (l11_nest a b (Word.tri c d e) a a)))

/-- the glue: `[[a b c] d e] ~ [a b [c d e]]` -/
theorem l11_glue (a b c d e : Word) :
    Least11 F B T (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  l11_trans (l11_nest a b c d e) (l11_n23 a b c d e)

/-- the carry at the third place -/
theorem l11_c3 {u v : Word} (a b : Word) (h : Least11 F B T u v) :
    Least11 F B T (Word.tri a b u) (Word.tri a b v) :=
  l11_pullB (a := a) (b := a) (l11_trans (l11_nest a b u a a)
    (l11_trans (l11_carry a a (l11_carry b a h)) (l11_symm (l11_nest a b v a a))))

/-- the carry at the first place -/
theorem l11_c1 {u v : Word} (b c : Word) (h : Least11 F B T u v) :
    Least11 F B T (Word.tri u b c) (Word.tri v b c) :=
  l11_pullF (a := b) (b := b) (l11_trans (l11_symm (l11_n23 b b u b c))
    (l11_trans (l11_carry b c (l11_carry b b h)) (l11_n23 b b v b c)))

/-- the carry in the three places at once -/
theorem l11_cong {u u' c c' v v' : Word} (hu : Least11 F B T u u') (hc : Least11 F B T c c')
    (hv : Least11 F B T v v') : Least11 F B T (Word.tri u c v) (Word.tri u' c' v') :=
  l11_trans (l11_c1 c v hu) (l11_trans (l11_carry u' v hc) (l11_c3 u' c' hv))

/-- four words behind a word `u`, in front of `t t`, read as one word in the middle place -/
theorem l11_rowB (u p1 p2 p3 p4 t : Word) :
    Least11 F B T (Word.tri (Word.tri (Word.tri u p1 p2) p3 p4) t t)
      (Word.tri u (Word.tri p1 p2 (Word.tri p3 p4 t)) t) :=
  l11_trans (l11_trans (l11_trans (l11_c1 t t (l11_glue u p1 p2 p3 p4)) (l11_glue u p1 (Word.tri p2 p3 p4) t t))
      (l11_c3 u p1 (l11_glue p2 p3 p4 t t)))
    (l11_symm (l11_trans (l11_n23 u p1 p2 (Word.tri p3 p4 t) t) (l11_c3 u p1 (l11_n23 p2 p3 p4 t t))))

/-- four words behind a word `t`, in the middle place, read in front of a word `w` -/
theorem l11_rowF (p1 p2 p3 p4 t w : Word) :
    Least11 F B T (Word.tri t (Word.tri (Word.tri t p1 p2) p3 p4) w)
      (Word.tri t t (Word.tri p1 p2 (Word.tri p3 p4 w))) :=
  l11_trans (l11_carry t w (l11_glue t p1 p2 p3 p4))
    (l11_trans (l11_n23 t t p1 (Word.tri p2 p3 p4) w) (l11_c3 t t (l11_n23 p1 p2 p3 p4 w)))

/-- the exchange in front of every word, from its tie at the pivot `q` -/
theorem l11_exch {p q r : Word}
    (h : Least11 F B T (Word.tri p q (Word.tri q q q)) (Word.tri q q (Word.tri q r q))) (w : Word) :
    Least11 F B T (Word.tri p q (Word.tri q q w)) (Word.tri q q (Word.tri q r w)) :=
  l11_pullF (a := q) (b := q) (l11_trans (l11_symm (l11_rowF p q q q q w)) (l11_trans
    (l11_carry q w (l11_pullB (a := q) (b := q) (l11_trans (l11_rowB q p q q q q)
      (l11_trans (l11_carry q q h) (l11_symm (l11_rowB q q q q r q))))))
    (l11_rowF q q q r q w)))

/-- **`Least11` ties what `Least` ties**: the eleven lines give the twenty-one rules of the cube law -/
theorem least11_of_least {u v : Word} (h : Least T F B u v) : Least11 F B T u v :=
  h (Least11 F B T) l11_refl (fun hs hc => l11_trans (l11_symm hs) hc) l11_cong
    (fun a b d e => l11_nest a b T d e) (fun a b d e => l11_nest a b F d e) (fun a b d e => l11_nest a b B d e)
    (fun a b d e => l11_n23 a b T d e) (fun a b d e => l11_n23 a b F d e) (fun a b d e => l11_n23 a b B d e)
    (l11_exch l11_eFTB) (l11_exch l11_eBTF) (l11_exch l11_eTFB) (l11_exch l11_eBFT) (l11_exch l11_eTBF)
    (l11_exch l11_eFBT)
    l11_pullF l11_pullF l11_pullF l11_pullB l11_pullB l11_pullB

end

/-! ## At the letters: the monoid `Q6` -/

/-- the letters of the prelude at the frame of the model: `(x, y, z) = (T, F, B) = (A, C, B)` -/
theorem q6_ev11 {u v : Word} (h : Least11 Word.C Word.B Word.A u v) : QEq (str u) (str v) :=
  h (fun u v => QEq (str u) (str v))
    (fun _ _ a c h => qeq_app (qeq_app (QEq.refl (str a)) h) (QEq.refl (str c)))
    (fun a b _ _ h => qeq_cancel_left (str a ++ str b) h)
    (fun a b u v h => by
      change QEq (str u ++ str a ++ str b) (str v ++ str a ++ str b) at h
      rw [app_assoc, app_assoc] at h
      exact qeq_cancel_right (str a ++ str b) h)
    (qfw [] (str Word.A) .x .z) (qfw [] (str Word.A) .x .y) (qfw [] (str Word.C) .y .x)
    (qfw [] (str Word.C) .y .z) (qfw [] (str Word.B) .z .x) (qfw [] (str Word.B) .z .y)
    (fun _ _ _ h k => QEq.trans h (QEq.symm k))
    (fun a b l d e => qeq_of_eq (n12_fst (str a) (str b) (str l) (str d) (str e)))

/-- **`Least11` at the letters ties exactly the words whose strings are equal in `Q6`**: the eleven rules of the
prelude derive exactly the equalities of `Q6` between words -/
theorem q6_free11 {u v : Word} : Least11 Word.C Word.B Word.A u v ↔ QEq (str u) (str v) :=
  ⟨q6_ev11, fun h => least11_of_least (q6_free.2 h)⟩

/-- the eleven rules and the twenty-one of the cube law tie the same words at the letters -/
theorem least11_iff_least {u v : Word} : Least11 Word.C Word.B Word.A u v ↔ Least Word.A Word.C Word.B u v :=
  Iff.trans q6_free11 (Iff.symm q6_free)

/-- the eleven rules tie no two letters: `F` and `B` -/
theorem l11_apart_FB (h : Least11 Word.C Word.B Word.A Word.C Word.B) : False :=
  nomatch (qeq_iff_nf.1 (q6_ev11 h) : qnf [.y] = qnf [.z])

/-- the eleven rules tie no two letters: `B` and `T` -/
theorem l11_apart_BT (h : Least11 Word.C Word.B Word.A Word.B Word.A) : False :=
  nomatch (qeq_iff_nf.1 (q6_ev11 h) : qnf [.z] = qnf [.x])

/-- the eleven rules tie no two letters: `T` and `F` -/
theorem l11_apart_TF (h : Least11 Word.C Word.B Word.A Word.A Word.C) : False :=
  nomatch (qeq_iff_nf.1 (q6_ev11 h) : qnf [.x] = qnf [.y])

#print axioms l11_carry
#print axioms l11_pullF
#print axioms l11_pullB
#print axioms l11_eBTF
#print axioms l11_eFTB
#print axioms l11_eTFB
#print axioms l11_eBFT
#print axioms l11_eTBF
#print axioms l11_eFBT
#print axioms l11_meet
#print axioms l11_nest
#print axioms l11_refl
#print axioms l11_symm
#print axioms l11_trans
#print axioms l11_n23
#print axioms l11_glue
#print axioms l11_c3
#print axioms l11_c1
#print axioms l11_cong
#print axioms l11_rowB
#print axioms l11_rowF
#print axioms l11_exch
#print axioms least11_of_least
#print axioms q6_ev11
#print axioms q6_free11
#print axioms least11_iff_least
#print axioms l11_apart_FB
#print axioms l11_apart_BT
#print axioms l11_apart_TF

end Tristar3.Bridge
