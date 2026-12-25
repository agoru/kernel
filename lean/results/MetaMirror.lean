module

prelude
public import Base6
public import ENative

/-! The reading backwards. The act read backwards is the act with its outer places exchanged, `[c b a]` for `[a b c]`.
Each of the eleven lines, written out at the act with its outer places exchanged, is a theorem over the lines here:
carry is carry, the two pulls exchange, the meet is the meet, the nest read backwards is the nesting moved to the
third place (`Base6.n23`), and each cube clause read backwards is the flip of the clause that exchanges its front and
back letters (`flip4`). One theorem of the kernel is read backwards here: `lapB_w_mirror`, the sixth-power tie in
front of a word variable (`ThmEN.lapF_w`) read backwards, the tie behind it, a chain over the lines from
`ThmEN.lapF_w` at the written word `F`. That every theorem over the lines holds read backwards is not proved here: no
statement or proof here passes an act or a context as a function of words. Each a term over the lines it names, with
no axiom.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

@[expose] public section

namespace Tristar3
namespace MetaMirror

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- the flip of a row of four: a tie in front of one word `t` is the tie behind every word `w`. The tie carried
into the middle place of `[w _ t]`, each side nested twice to `[[[w p q] r s] t t]`, and `t t` pulled off behind -/
theorem flip4 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p q r s p' q' r' s' t : Word} (h : K (tri p q (tri r s t)) (tri p' q' (tri r' s' t))) (w : Word) :
    K (tri (tri w p q) r s) (tri (tri w p' q') r' s') :=
  pullB t t _ _
    (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (nest (tri w p q) r s t t) (nest w p q (tri r s t) t))
      (Base6.trans meet nest pullF (carry _ _ w t h)
        (Base6.symm meet nest pullF
          (Base6.trans meet nest pullF (nest (tri w p' q') r' s' t t) (nest w p' q' (tri r' s' t) t)))))

/-- the clause `[p q [q q w]] ~ [q q [q r w]]` read backwards, `[[w q q] q p] ~ [[w r q] q q]`, from the clause
that exchanges `p` and `r`, `[r q [q q w]] ~ [q q [q p w]]`, flipped -/
theorem clause_m (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p q r : Word} (e : ∀ w : Word, K (tri r q (tri q q w)) (tri q q (tri q p w))) :
    ∀ w : Word, K (tri (tri w q q) q p) (tri (tri w r q) q q) :=
  fun w => Base6.symm meet nest pullF (flip4 carry pullF pullB meet nest (e w) w)

/-- the nest read backwards: `[e d [l b a]] ~ [e [d l b] a]`, the nesting moved to the third place, read back -/
theorem nest_m (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) :
    ∀ a b l d e : Word, K (tri e d (tri l b a)) (tri e (tri d l b) a) :=
  fun a b l d e => Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest e d l b a)

/-- carry read backwards: carry with the outer places exchanged -/
theorem carry_m (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) :
    ∀ u v a c : Word, K u v → K (tri c u a) (tri c v a) :=
  fun u v a c h => carry u v c a h

/-- the pull in front read backwards is the pull behind -/
theorem pullF_m (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) :
    ∀ a b u v : Word, K (tri u b a) (tri v b a) → K u v :=
  fun a b u v h => pullB b a u v h

/-- the pull behind read backwards is the pull in front -/
theorem pullB_m (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) :
    ∀ a b u v : Word, K (tri b a u) (tri b a v) → K u v :=
  fun a b u v h => pullF b a u v h

section Lines
variable {F B T : Word}

/-- the six clauses read backwards, each the flip of a line -/
theorem eBTF_m (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    ∀ w : Word, K (tri (tri w T T) T B) (tri (tri w F T) T T) :=
  clause_m carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFTB)
theorem eFTB_m (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) :
    ∀ w : Word, K (tri (tri w T T) T F) (tri (tri w B T) T T) :=
  fun w => (eBTF_m carry pullF pullB meet nest eBTF w)
theorem eTFB_m (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) :
    ∀ w : Word, K (tri (tri w F F) F T) (tri (tri w B F) F F) :=
  fun w => (eBTF_m carry pullF pullB meet nest eBFT w)
theorem eBFT_m (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    ∀ w : Word, K (tri (tri w F F) F B) (tri (tri w T F) F F) :=
  fun w => (eBTF_m carry pullF pullB meet nest eTFB w)
theorem eTBF_m (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) :
    ∀ w : Word, K (tri (tri w B B) B T) (tri (tri w F B) B B) :=
  fun w => (eBTF_m carry pullF pullB meet nest eFBT w)
theorem eFBT_m (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    ∀ w : Word, K (tri (tri w B B) B F) (tri (tri w T B) B B) :=
  fun w => (eBTF_m carry pullF pullB meet nest eTBF w)

/-- the sixth-power tie in front of a word variable (`ThmEN.lapF_w`) read backwards: the sixth-power tie behind it.
`ThmEN.lapF_w` at the written word `F` carried into the middle place of `[w _ F]`, each side nested three times to
`[[[[w l l] l l] l l] F F]` (`l` is `F` on one side, `T` on the other), and `F F` pulled off behind -/
theorem lapB_w_mirror (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (w : Word) :
    K (tri (tri (tri w F F) F F) F F) (tri (tri (tri w T T) T T) T T) :=
  pullB F F _ _
    (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (nest (tri (tri w F F) F F) F F F F)
        (Base6.trans meet nest pullF (nest (tri w F F) F F (tri F F F) F)
          (nest w F F (tri F F (tri F F F)) F)))
      (Base6.trans meet nest pullF
        (carry _ _ w F (ThmEN.lapF_w carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F))
        (Base6.symm meet nest pullF
          (Base6.trans meet nest pullF (nest (tri (tri w T T) T T) T T F F)
            (Base6.trans meet nest pullF (nest (tri w T T) T T (tri T T F) F)
              (nest w T T (tri T T (tri T T F)) F))))))

end Lines

end MetaMirror
end Tristar3

#print axioms Tristar3.MetaMirror.flip4
#print axioms Tristar3.MetaMirror.clause_m
#print axioms Tristar3.MetaMirror.nest_m
#print axioms Tristar3.MetaMirror.carry_m
#print axioms Tristar3.MetaMirror.pullF_m
#print axioms Tristar3.MetaMirror.pullB_m
#print axioms Tristar3.MetaMirror.eBTF_m
#print axioms Tristar3.MetaMirror.eFTB_m
#print axioms Tristar3.MetaMirror.eTFB_m
#print axioms Tristar3.MetaMirror.eBFT_m
#print axioms Tristar3.MetaMirror.eTBF_m
#print axioms Tristar3.MetaMirror.eFBT_m
#print axioms Tristar3.MetaMirror.lapB_w_mirror
