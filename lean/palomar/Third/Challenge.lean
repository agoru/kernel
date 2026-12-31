module

/-!
# The derivations of the ternary kernel, continued: short strings and far clauses

This is the third Palomar entry of the derivations of the article "A self-similar ternary kernel: the laws of three
letters under one ternary product" (doi:10.5281/zenodo.25063756); the numbers are those of the article.
The derivations have three entries, which Palomar's cap of 1,000 lines on a Challenge file keeps apart: the first, in
`palomar/`, has the prelude's parts, the general lemmas, the centre, the clauses in front of every word and behind it,
the clauses at the cubes and at the fifth powers, the merge and the odd powers up to the ninth; the second, in
`palomar/Second/`, the turns, the odd powers from the eleventh to the 21st, the cubes against the turn and the cube
clause at two depths; the third, in `palomar/Third/`, the short strings, the folds at a letter congruent to its cube and
the far clauses.

The kernel has one ternary operation `[u c w]`, here `tri u c w`, on a sort of words, three letters and one relation
`~`, here `K`; a pair `u ~ v` is a tie. Its prelude is twelve laws (Definition 2.4). Here, as in the article's
formalization, the sort of words, the operation, the letters and the relation are variables, and the laws are
hypotheses: no type of words is declared, so there is no recursor and no induction to use, and no statement names an
empty word. Every theorem below is a derivation: its hypotheses are laws, written as the prelude writes them and under
its names, word variables and, for a derived rule, ties of words; its conclusion is a tie. The file defines nothing. The
signature and the laws are variables, declared at the head of each section, and each theorem includes the laws it takes,
and no others.

The twelve laws, over the words `Word`, the operation `tri`, the letters `F`, `B`, `T` and the relation `K` (the article
prints the letters `T`, `F`, `B` as `x`, `y`, `z`, and the exchanges `eBTF`, `eFTB`, `eTFB`, `eBFT`, `eTBF`, `eFBT` as
`ezxy`, `eyxz`, `exyz`, `ezyx`, `exzy`, `eyzx`): compatibility and cancellation in the middle place (`pushM`, `pullM`),
symmetry (`sym`), the six exchanges, each a closed tie at its pivot, `[p q [q q q]] ~ [q q [q r q]]` with front `p`,
cube `q` and back `r`, one for each order of the letters, associativity and its second link (`nest`, `tsen`), and
transitivity (`trans`). The folds and the far clauses take the five laws of the eleven-law form that name no
letter: `nest`, one of the twelve; `carry`, compatibility, which is `pushM` under another name; and three that the
twelve do not write, `pullF`, `pullB` (cancellation in the last and in the first place) and `meet` (two words congruent
to a third are congruent). The first entry derives these three from the twelve (its first section, `PreludeLines`).

The theorems are grouped under the statements of the article that they formalize:

* Short strings at two letters (Derived rule 5.13).
* The clauses (C) at a letter congruent to its cube (Derived rule 5.18, item 1).
* The far clauses (Derived rule 7.6).

The proofs in `Solution` use no axiom. Palomar's checkers read the core library of Lean that the exported environment
carries, so the configuration permits its three standard axioms; no theorem here depends on any.
-/

set_option linter.unusedVariables false

@[expose] public section

namespace TernaryKernel

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v)
variable (sym : ∀ (a b : Word), K a b → K b a)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e)))
variable (trans : ∀ (a b c : Word), K a b → K b c → K a c)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
variable (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
variable (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
variable (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
variable (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
variable (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))

/-! ## Short strings at two letters (Derived rule 5.13)

Here `L` is `x^6`, that is `T^6`, and `tau_a` exchanges the two letters other than `a`. The inverse of a string, up to a
power of `L`, is the string read backwards at the fifth powers. A string of two or of three letters followed
(`inverse_after_*`) or preceded (`inverse_before_*`) by it is congruent to `L^2` or to `L^3` in front of every word, and
a string of two letters followed by it also behind a word (`inverse_after_behind_*`); at `xx` and `xxx` the two sides
are one word, and neither is listed. And `a^3 b a^3 ~ a^6 tau_a(b)` in front of every two words (`screw3_*`), where
`a^6` is congruent to `L`. Each is `Tristar3.Restated.Lines.One.<name>`. The cancellations along `[a b _]` and `[_ a b]`
of the same statement are, at every two words `a`, `b`, `PreludeLines.pullF_of` and `PreludeLines.pullB_of` of the first
entry, from the twelve laws. -/

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT
theorem Lines.One.inverse_after_zx (w : Word) : K (tri B T (tri T T (tri T T (tri T B (tri B B (tri B B w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_after_zxx (w : Word) : K (tri B T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_xzx (w : Word) : K (tri T B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_xz (w : Word) : K (tri B B (tri B B (tri B T (tri T T (tri T T (tri T B w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_before_xxz (w : Word) : K (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_xzx (w : Word) : K (tri T T (tri T T (tri T B (tri B B (tri B B (tri T T (tri T T
    (tri T T (tri B T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_behind_yx (w : Word) : K (tri (tri (tri (tri (tri (tri w F T) T T) T T) T F) F F) F F)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF
theorem Lines.One.inverse_after_yyy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_behind_xy (w : Word) : K (tri (tri (tri (tri (tri (tri w T F) F F) F F) F T) T T) T T)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) := sorry
theorem Lines.One.inverse_before_yyy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_xyy (w : Word) : K (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_xyy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T T
    (tri T T (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_yx (w : Word) : K (tri T T (tri T T (tri T F (tri F F (tri F F (tri F T w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_after_yy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_after_yyx (w : Word) : K (tri F F (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_yxx (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri F F (tri F F
    (tri F F (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_yy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_before_yyx (w : Word) : K (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_xxy (w : Word) : K (tri T T (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_xy (w : Word) : K (tri T F (tri F F (tri F F (tri F T (tri T T (tri T T w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
end

include tri F B T K pushM pullM sym nest tsen trans eFBT in
theorem Lines.One.screw3_zy (p w : Word) : K (tri B B (tri B B (tri B B (tri T p w)))) (tri B B (tri B F (tri B B (tri
    B p w)))) := sorry

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem Lines.One.inverse_after_zxy (w : Word) : K (tri B T (tri F F (tri F F (tri F F (tri T T (tri T T (tri T B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_xzy (w : Word) : K (tri F F (tri F F (tri F B (tri B B (tri B B (tri T T (tri T T
    (tri T T (tri B F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_behind_yy (w : Word) : K (tri (tri (tri (tri (tri (tri w F F) F F) F F) F F) F F) F F)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) := sorry
theorem Lines.One.inverse_before_xyz (w : Word) : K (tri B B (tri B B (tri B F (tri F F (tri F F (tri T T (tri T T
    (tri T T (tri F B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_behind_zz (w : Word) : K (tri (tri (tri (tri (tri (tri w B B) B B) B B) B B) B B) B B)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) := sorry
theorem Lines.One.inverse_before_zxy (w : Word) : K (tri F F (tri F F (tri F T (tri T T (tri T T (tri B B (tri B B
    (tri B B (tri T F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_yxz (w : Word) : K (tri B B (tri B B (tri B T (tri T T (tri T T (tri F F (tri F F
    (tri F F (tri T B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_yzx (w : Word) : K (tri F B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_behind_yz (w : Word) : K (tri (tri (tri (tri (tri (tri w F B) B B) B B) B F) F F) F F)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) := sorry
theorem Lines.One.inverse_after_behind_zy (w : Word) : K (tri (tri (tri (tri (tri (tri w B F) F F) F F) F B) B B) B B)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) := sorry
theorem Lines.One.inverse_after_yxz (w : Word) : K (tri F T (tri B B (tri B B (tri B B (tri T T (tri T T (tri T F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_zyx (w : Word) : K (tri B F (tri T T (tri T T (tri T T (tri F F (tri F F (tri F B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
theorem Lines.One.inverse_after_yxy (w : Word) : K (tri F T (tri F F (tri F F (tri F F (tri T T (tri T T (tri T F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_yxy (w : Word) : K (tri F F (tri F F (tri F T (tri T T (tri T T (tri F F (tri F F
    (tri F F (tri T F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
theorem Lines.One.inverse_before_zyy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B B
    (tri B B (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_yzy (w : Word) : K (tri F B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_zy (w : Word) : K (tri F F (tri F F (tri F B (tri B B (tri B B (tri B F w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_after_yz (w : Word) : K (tri F B (tri B B (tri B B (tri B F (tri F F (tri F F w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_after_xyz (w : Word) : K (tri T F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_yyz (w : Word) : K (tri F F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_zyx (w : Word) : K (tri T T (tri T T (tri T F (tri F F (tri F F (tri B B (tri B B
    (tri B B (tri F T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_yzz (w : Word) : K (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_yzy (w : Word) : K (tri F F (tri F F (tri F B (tri B B (tri B B (tri F F (tri F F
    (tri F F (tri B F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_zzy (w : Word) : K (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT
theorem Lines.One.inverse_after_behind_xz (w : Word) : K (tri (tri (tri (tri (tri (tri w T B) B B) B B) B T) T T) T T)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) := sorry
theorem Lines.One.inverse_before_zxx (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri B B (tri B B
    (tri B B (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_xzz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri T T (tri T T
    (tri T T (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_zzx (w : Word) : K (tri B B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_xxz (w : Word) : K (tri T T (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_zz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_before_zx (w : Word) : K (tri T T (tri T T (tri T B (tri B B (tri B B (tri B T w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_after_xz (w : Word) : K (tri T B (tri B B (tri B B (tri B T (tri T T (tri T T w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_before_zz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_before_zzx (w : Word) : K (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_zzz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_xzz (w : Word) : K (tri T B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_zzz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT
theorem Lines.One.inverse_before_zxz (w : Word) : K (tri B B (tri B B (tri B T (tri T T (tri T T (tri B B (tri B B
    (tri B B (tri T B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_yzz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F
    (tri F F (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_yyz (w : Word) : K (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_zxz (w : Word) : K (tri B T (tri B B (tri B B (tri B B (tri T T (tri T T (tri T B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_xzy (w : Word) : K (tri T B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_zyz (w : Word) : K (tri B F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_zzy (w : Word) : K (tri B B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_zyz (w : Word) : K (tri B B (tri B B (tri B F (tri F F (tri F F (tri B B (tri B B
    (tri B B (tri F B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_yzx (w : Word) : K (tri T T (tri T T (tri T B (tri B B (tri B B (tri F F (tri F F
    (tri F F (tri B T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_yz (w : Word) : K (tri B B (tri B B (tri B F (tri F F (tri F F (tri F B w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_after_zy (w : Word) : K (tri B F (tri F F (tri F F (tri F B (tri B B (tri B B w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_after_zyy (w : Word) : K (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF
theorem Lines.One.inverse_after_behind_zx (w : Word) : K (tri (tri (tri (tri (tri (tri w B T) T T) T T) T B) B B) B B)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) := sorry
theorem Lines.One.inverse_before_xxy (w : Word) : K (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_after_yx (w : Word) : K (tri F T (tri T T (tri T T (tri T F (tri F F (tri F F w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_after_yxx (w : Word) : K (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_xyx (w : Word) : K (tri T T (tri T T (tri T F (tri F F (tri F F (tri T T (tri T T
    (tri T T (tri F T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
theorem Lines.One.inverse_before_xy (w : Word) : K (tri F F (tri F F (tri F T (tri T T (tri T T (tri T F w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Lines.One.inverse_after_xyx (w : Word) : K (tri T F (tri T T (tri T T (tri T T (tri F F (tri F F (tri F T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) := sorry
end

include tri F B T K pushM pullM sym nest tsen trans eBFT in
theorem Lines.One.screw3_yz (p w : Word) : K (tri F F (tri F F (tri F F (tri T p w)))) (tri F F (tri F B (tri F F (tri
    F p w)))) := sorry

include tri F B T K pushM pullM sym nest tsen trans eTBF in
theorem Lines.One.screw3_zx (p w : Word) : K (tri B B (tri B B (tri B B (tri F p w)))) (tri B B (tri B T (tri B B (tri
    B p w)))) := sorry

include tri F B T K pushM pullM sym nest tsen trans eFTB in
theorem Lines.One.screw3_xy (p w : Word) : K (tri T T (tri T T (tri T T (tri B p w)))) (tri T T (tri T F (tri T T (tri
    T p w)))) := sorry

include tri F B T K pushM pullM sym nest tsen trans eBTF in
theorem Lines.One.screw3_xz (p w : Word) : K (tri T T (tri T T (tri T T (tri F p w)))) (tri T T (tri T B (tri T T (tri
    T p w)))) := sorry

include tri F B T K pushM pullM sym nest tsen trans eTFB in
theorem Lines.One.screw3_yx (p w : Word) : K (tri F F (tri F F (tri F F (tri B p w)))) (tri F F (tri F T (tri F F (tri
    F p w)))) := sorry

end

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
variable (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
variable (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
variable (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
variable (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
variable (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (carry : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullF : ∀ (a b u v : Word), K (tri a b u) (tri a b v) → K u v)
variable (pullB : ∀ (a b u v : Word), K (tri u a b) (tri v a b) → K u v)
variable (meet : ∀ (a b c : Word), K a c → K b c → K a b)

/-! ## The clauses (C) at a letter congruent to its cube (Derived rule 5.18, item 1)

Over the five laws of the eleven-law form that name no letter and the exchange at a letter, with the premise that the
cube of that letter is congruent to it, `[T T T] ~ T`: the fold `[b T w] ~ [T c w]`, `c` the twist of `b` at `T`, in
front of every word (`fold_BTF` and its five kin). Each is a derived rule, `Tristar3.Star.<name>`. -/

include tri F B T K nest eBTF carry pullF pullB meet in
theorem Star.fold_BTF (hT : K (tri T T T) T) (w : Word) : K (tri B T w) (tri T F w) := sorry

include tri F B T K nest eFTB carry pullF pullB meet in
theorem Star.fold_FTB (hT : K (tri T T T) T) (w : Word) : K (tri F T w) (tri T B w) := sorry

include tri F B T K nest eTFB carry pullF pullB meet in
theorem Star.fold_TFB (hF : K (tri F F F) F) (w : Word) : K (tri T F w) (tri F B w) := sorry

include tri F B T K nest eBFT carry pullF pullB meet in
theorem Star.fold_BFT (hF : K (tri F F F) F) (w : Word) : K (tri B F w) (tri F T w) := sorry

include tri F B T K nest eTBF carry pullF pullB meet in
theorem Star.fold_TBF (hB : K (tri B B B) B) (w : Word) : K (tri T B w) (tri B F w) := sorry

include tri F B T K nest eFBT carry pullF pullB meet in
theorem Star.fold_FBT (hB : K (tri B B B) B) (w : Word) : K (tri F B w) (tri B T w) := sorry

end

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (carry : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullF : ∀ (a b u v : Word), K (tri a b u) (tri a b v) → K u v)
variable (pullB : ∀ (a b u v : Word), K (tri u a b) (tri v a b) → K u v)
variable (meet : ∀ (a b c : Word), K a c → K b c → K a b)

/-! ## The far clauses (Derived rule 7.6)

Six words `a` to `f`, over the five laws of the eleven-law form that name no letter, with four clauses of the
tetrahedral gluing as premises, each a closed tie at its pivot: `k^4 m l^3 w ~ k^4 l^3 m w` (`bond4_*`, item 1) and `m
l^3 w ~ l^3 m w` (`bond_*`, item 2) in front of every word, at each far pair `(l, m)` in either order and each load `k`
that crosses it, the name giving `m`, `l` three times, then `k`. Each is a derived rule, `Tristar3.Tetra.<name>`. -/

section
include tri K nest carry pullF pullB meet
theorem Tetra.bond4_caaa_b {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_fad : K
    (tri f a (tri a a a)) (tri a a (tri a d a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_fbc : K
    (tri f b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri b b (tri b b (tri c a (tri a a w)))) (tri b b
    (tri b b (tri a a (tri a c w)))) := sorry
theorem Tetra.bond4_caaa_d {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_daf : K
    (tri d a (tri a a a)) (tri a a (tri a f a))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_bfc : K
    (tri b f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri d d (tri d d (tri c a (tri a a w)))) (tri d d
    (tri d d (tri a a (tri a c w)))) := sorry
theorem Tetra.bond4_caaa_e {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_daf : K
    (tri d a (tri a a a)) (tri a a (tri a f a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_fbc : K
    (tri f b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri e e (tri e e (tri c a (tri a a w)))) (tri e e
    (tri e e (tri a a (tri a c w)))) := sorry
theorem Tetra.bond4_caaa_f {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_fad : K
    (tri f a (tri a a a)) (tri a a (tri a d a))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_bfc : K
    (tri b f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri f f (tri f f (tri c a (tri a a w)))) (tri f f
    (tri f f (tri a a (tri a c w)))) := sorry
theorem Tetra.bond4_accc_b {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_dfa : K
    (tri d f (tri f f f)) (tri f f (tri f a f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_bcf : K
    (tri b c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri b b (tri b b (tri a c (tri c c w)))) (tri b b
    (tri b b (tri c c (tri c a w)))) := sorry
theorem Tetra.bond4_accc_d {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_fda : K
    (tri f d (tri d d d)) (tri d d (tri d a d))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_fcb : K
    (tri f c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri d d (tri d d (tri a c (tri c c w)))) (tri d d
    (tri d d (tri c c (tri c a w)))) := sorry
theorem Tetra.bond4_accc_e {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_fda : K
    (tri f d (tri d d d)) (tri d d (tri d a d))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_bcf : K
    (tri b c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri e e (tri e e (tri a c (tri c c w)))) (tri e e
    (tri e e (tri c c (tri c a w)))) := sorry
theorem Tetra.bond4_accc_f {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_dfa : K
    (tri d f (tri f f f)) (tri f f (tri f a f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_fcb : K
    (tri f c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri f f (tri f f (tri a c (tri c c w)))) (tri f f
    (tri f f (tri c c (tri c a w)))) := sorry
theorem Tetra.bond4_dbbb_a {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_fad : K
    (tri f a (tri a a a)) (tri a a (tri a d a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_fbc : K
    (tri f b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri a a (tri a a (tri d b (tri b b w)))) (tri a a
    (tri a a (tri b b (tri b d w)))) := sorry
theorem Tetra.bond4_dbbb_c {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_afd : K
    (tri a f (tri f f f)) (tri f f (tri f d f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_cbf : K
    (tri c b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri c c (tri c c (tri d b (tri b b w)))) (tri c c
    (tri c c (tri b b (tri b d w)))) := sorry
theorem Tetra.bond4_dbbb_e {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_fad : K
    (tri f a (tri a a a)) (tri a a (tri a d a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_cbf : K
    (tri c b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri e e (tri e e (tri d b (tri b b w)))) (tri e e
    (tri e e (tri b b (tri b d w)))) := sorry
theorem Tetra.bond4_dbbb_f {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_afd : K
    (tri a f (tri f f f)) (tri f f (tri f d f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_fbc : K
    (tri f b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri f f (tri f f (tri d b (tri b b w)))) (tri f f
    (tri f f (tri b b (tri b d w)))) := sorry
theorem Tetra.bond4_bddd_a {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_adf : K
    (tri a d (tri d d d)) (tri d d (tri d f d))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_cfb : K
    (tri c f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri a a (tri a a (tri b d (tri d d w)))) (tri a a
    (tri a a (tri d d (tri d b w)))) := sorry
theorem Tetra.bond4_bddd_c {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_fda : K
    (tri f d (tri d d d)) (tri d d (tri d a d))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_fcb : K
    (tri f c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri c c (tri c c (tri b d (tri d d w)))) (tri c c
    (tri c c (tri d d (tri d b w)))) := sorry
theorem Tetra.bond4_bddd_e {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_adf : K
    (tri a d (tri d d d)) (tri d d (tri d f d))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_fcb : K
    (tri f c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri e e (tri e e (tri b d (tri d d w)))) (tri e e
    (tri e e (tri d d (tri d b w)))) := sorry
theorem Tetra.bond4_bddd_f {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_fda : K
    (tri f d (tri d d d)) (tri d d (tri d a d))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_cfb : K
    (tri c f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri f f (tri f f (tri b d (tri d d w)))) (tri f f
    (tri f f (tri d d (tri d b w)))) := sorry
theorem Tetra.bond4_feee_a {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_daf : K
    (tri d a (tri a a a)) (tri a a (tri a f a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_cbf : K
    (tri c b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri a a (tri a a (tri f e (tri e e w)))) (tri a a
    (tri a a (tri e e (tri e f w)))) := sorry
theorem Tetra.bond4_feee_b {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_daf : K
    (tri d a (tri a a a)) (tri a a (tri a f a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_cbf : K
    (tri c b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri b b (tri b b (tri f e (tri e e w)))) (tri b b
    (tri b b (tri e e (tri e f w)))) := sorry
theorem Tetra.bond4_feee_c {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_adf : K
    (tri a d (tri d d d)) (tri d d (tri d f d))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_bcf : K
    (tri b c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri c c (tri c c (tri f e (tri e e w)))) (tri c c
    (tri c c (tri e e (tri e f w)))) := sorry
theorem Tetra.bond4_feee_d {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_adf : K
    (tri a d (tri d d d)) (tri d d (tri d f d))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_bcf : K
    (tri b c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri d d (tri d d (tri f e (tri e e w)))) (tri d d
    (tri d d (tri e e (tri e f w)))) := sorry
theorem Tetra.bond4_efff_a {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_afd : K
    (tri a f (tri f f f)) (tri f f (tri f d f))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_bfc : K
    (tri b f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri a a (tri a a (tri e f (tri f f w)))) (tri a a
    (tri a a (tri f f (tri f e w)))) := sorry
theorem Tetra.bond4_efff_b {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_afd : K
    (tri a f (tri f f f)) (tri f f (tri f d f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_bfc : K
    (tri b f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri b b (tri b b (tri e f (tri f f w)))) (tri b b
    (tri b b (tri f f (tri f e w)))) := sorry
theorem Tetra.bond4_efff_c {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_dfa : K
    (tri d f (tri f f f)) (tri f f (tri f a f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_cfb : K
    (tri c f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri c c (tri c c (tri e f (tri f f w)))) (tri c c
    (tri c c (tri f f (tri f e w)))) := sorry
theorem Tetra.bond4_efff_d {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_dfa : K
    (tri d f (tri f f f)) (tri f f (tri f a f))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_cfb : K
    (tri c f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri d d (tri d d (tri e f (tri f f w)))) (tri d d
    (tri d d (tri f f (tri f e w)))) := sorry
theorem Tetra.bond_caaa_b {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_fad : K (tri
    f a (tri a a a)) (tri a a (tri a d a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_fbc : K (tri f
    b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri c a (tri a a w)) (tri a a (tri a c w)) := sorry
theorem Tetra.bond_caaa_d {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_daf : K (tri
    d a (tri a a a)) (tri a a (tri a f a))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_bfc : K (tri b
    f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri c a (tri a a w)) (tri a a (tri a c w)) := sorry
theorem Tetra.bond_caaa_e {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_daf : K (tri
    d a (tri a a a)) (tri a a (tri a f a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_fbc : K (tri f
    b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri c a (tri a a w)) (tri a a (tri a c w)) := sorry
theorem Tetra.bond_caaa_f {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_fad : K (tri
    f a (tri a a a)) (tri a a (tri a d a))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_bfc : K (tri b
    f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri c a (tri a a w)) (tri a a (tri a c w)) := sorry
theorem Tetra.bond_accc_b {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_dfa : K (tri
    d f (tri f f f)) (tri f f (tri f a f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_bcf : K (tri b
    c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri a c (tri c c w)) (tri c c (tri c a w)) := sorry
theorem Tetra.bond_accc_d {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_fda : K (tri
    f d (tri d d d)) (tri d d (tri d a d))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_fcb : K (tri f
    c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri a c (tri c c w)) (tri c c (tri c a w)) := sorry
theorem Tetra.bond_accc_e {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_fda : K (tri
    f d (tri d d d)) (tri d d (tri d a d))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_bcf : K (tri b
    c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri a c (tri c c w)) (tri c c (tri c a w)) := sorry
theorem Tetra.bond_accc_f {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_dfa : K (tri
    d f (tri f f f)) (tri f f (tri f a f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_fcb : K (tri f
    c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri a c (tri c c w)) (tri c c (tri c a w)) := sorry
theorem Tetra.bond_dbbb_a {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_fad : K (tri
    f a (tri a a a)) (tri a a (tri a d a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_fbc : K (tri f
    b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri d b (tri b b w)) (tri b b (tri b d w)) := sorry
theorem Tetra.bond_dbbb_c {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_afd : K (tri
    a f (tri f f f)) (tri f f (tri f d f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_cbf : K (tri c
    b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri d b (tri b b w)) (tri b b (tri b d w)) := sorry
theorem Tetra.bond_dbbb_e {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_fad : K (tri
    f a (tri a a a)) (tri a a (tri a d a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_cbf : K (tri c
    b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri d b (tri b b w)) (tri b b (tri b d w)) := sorry
theorem Tetra.bond_dbbb_f {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_afd : K (tri
    a f (tri f f f)) (tri f f (tri f d f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_fbc : K (tri f
    b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri d b (tri b b w)) (tri b b (tri b d w)) := sorry
theorem Tetra.bond_bddd_a {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_adf : K (tri
    a d (tri d d d)) (tri d d (tri d f d))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_cfb : K (tri c
    f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri b d (tri d d w)) (tri d d (tri d b w)) := sorry
theorem Tetra.bond_bddd_c {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_fda : K (tri
    f d (tri d d d)) (tri d d (tri d a d))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_fcb : K (tri f
    c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri b d (tri d d w)) (tri d d (tri d b w)) := sorry
theorem Tetra.bond_bddd_e {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_adf : K (tri
    a d (tri d d d)) (tri d d (tri d f d))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_fcb : K (tri f
    c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri b d (tri d d w)) (tri d d (tri d b w)) := sorry
theorem Tetra.bond_bddd_f {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_fda : K (tri
    f d (tri d d d)) (tri d d (tri d a d))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_cfb : K (tri c
    f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri b d (tri d d w)) (tri d d (tri d b w)) := sorry
theorem Tetra.bond_feee_a {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_daf : K (tri
    d a (tri a a a)) (tri a a (tri a f a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_cbf : K (tri c
    b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri f e (tri e e w)) (tri e e (tri e f w)) := sorry
theorem Tetra.bond_feee_b {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_daf : K (tri
    d a (tri a a a)) (tri a a (tri a f a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_cbf : K (tri c
    b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri f e (tri e e w)) (tri e e (tri e f w)) := sorry
theorem Tetra.bond_feee_c {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_adf : K (tri
    a d (tri d d d)) (tri d d (tri d f d))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_bcf : K (tri b
    c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri f e (tri e e w)) (tri e e (tri e f w)) := sorry
theorem Tetra.bond_feee_d {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_adf : K (tri
    a d (tri d d d)) (tri d d (tri d f d))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_bcf : K (tri b
    c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri f e (tri e e w)) (tri e e (tri e f w)) := sorry
theorem Tetra.bond_efff_a {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_afd : K (tri
    a f (tri f f f)) (tri f f (tri f d f))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_bfc : K (tri b
    f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri e f (tri f f w)) (tri f f (tri f e w)) := sorry
theorem Tetra.bond_efff_b {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_afd : K (tri
    a f (tri f f f)) (tri f f (tri f d f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_bfc : K (tri b
    f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri e f (tri f f w)) (tri f f (tri f e w)) := sorry
theorem Tetra.bond_efff_c {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_dfa : K (tri
    d f (tri f f f)) (tri f f (tri f a f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_cfb : K (tri c
    f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri e f (tri f f w)) (tri f f (tri f e w)) := sorry
theorem Tetra.bond_efff_d {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_dfa : K (tri
    d f (tri f f f)) (tri f f (tri f a f))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_cfb : K (tri c
    f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri e f (tri f f w)) (tri f f (tri f e w)) := sorry
end

end

end TernaryKernel
