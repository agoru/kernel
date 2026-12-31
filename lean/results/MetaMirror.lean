module

prelude
public import Base6

/-! The reading backwards. The act read backwards is the act with its outer places exchanged, `[c b a]` for `[a b c]`.
Each of the eleven lines, written out at the act with its outer places exchanged, is a theorem over the lines:
carry is carry, the two pulls exchange, the meet is the meet, the nest read backwards is the nesting moved to the
third place (`Base6.n23`), and each cube clause read backwards is the flip of the clause that exchanges its front and
back letters (`flip4`). One theorem of the kernel is read backwards: `lapB_w_mirror`, the sixth-power tie in
front of a word variable (`ThmEN.lapF_w`) read backwards, the tie behind it, a chain over the lines from
`ThmEN.lapF_w` at the written word `F`. That every theorem over the lines holds read backwards is not proved here: no
statement or proof here passes an act or a context as a function of words. Each a term over the lines it names, with
no axiom. The chains with no theorem below are in `restated/RestatedMetaMirror.lean`. -/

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

end MetaMirror
end Tristar3

#print axioms Tristar3.MetaMirror.flip4
#print axioms Tristar3.MetaMirror.clause_m
#print axioms Tristar3.MetaMirror.carry_m
#print axioms Tristar3.MetaMirror.pullF_m
#print axioms Tristar3.MetaMirror.pullB_m
