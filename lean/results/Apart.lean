module

prelude
public import Base6

/-! The apartness `Ap` beside the tie `K`, as lines dual to the prelude's own. The lines of `Ap` taken here:
`seed` (`T # F`, one line), `pushF`, `pushB` (the duals of the pulls in front and behind), `pullM` (the dual of the
push inside), `turn` (the dual of the meet at its second premise: `a # b` and `a ~ c` give `b # c`). Derived, each a
theorem over the lines it names (no axiom): the symmetry of `Ap`, the transport along ties on either side, the push
inside, the pulls in front and behind, the step that moves a pair across a cube (`conj`), and the five other ordered
pairs of letters from the one seed. -/

@[expose] public section

namespace Tristar3
namespace Apart

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {Ap : Word → Word → Prop}

/-- symmetry of the apartness: the dual of the meet at `c = a` -/
theorem asymm (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) {a b : Word} (h : Ap a b) : Ap b a :=
  turn a b a h (Base6.refl meet nest pullF a)
/-- transport along a tie on the left: `a # b` and `a ~ a'` give `a' # b` -/
theorem moveL (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) {a a' b : Word} (h : Ap a b) (k : K a a') : Ap a' b :=
  asymm meet nest pullF turn (turn a b a' h k)
/-- transport along a tie on the right: `a # b` and `b ~ b'` give `a # b'` -/
theorem moveR (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) {a b b' : Word} (h : Ap a b) (k : K b b') : Ap a b' :=
  turn b a b' (asymm meet nest pullF turn h) k
/-- the push inside: `[[a a u] c c]` nests to `[a [a u c] c]`; push in front and behind, move, pull the middle -/
theorem pushM (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pushF : ∀ a b u v : Word, Ap u v → Ap (tri a b u) (tri a b v))
    (pushB : ∀ a b u v : Word, Ap u v → Ap (tri u a b) (tri v a b))
    (pullM : ∀ u v a c : Word, Ap (tri a u c) (tri a v c) → Ap u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) (u v a c : Word) (h : Ap u v) :
    Ap (tri a u c) (tri a v c) :=
  pullM (tri a u c) (tri a v c) a c
    (moveR meet nest pullF turn
      (moveL meet nest pullF turn (pushB c c (tri a a u) (tri a a v) (pushF a a u v h)) (nest a a u c c))
      (nest a a v c c))
/-- the pull in front: `[[a b u] a a]` nests to `[a [b u a] a]`; push behind, move, pull the middle twice -/
theorem pullFa (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pushB : ∀ a b u v : Word, Ap u v → Ap (tri u a b) (tri v a b))
    (pullM : ∀ u v a c : Word, Ap (tri a u c) (tri a v c) → Ap u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) (a b u v : Word) (h : Ap (tri a b u) (tri a b v)) :
    Ap u v :=
  pullM u v b a (pullM (tri b u a) (tri b v a) a a
    (moveR meet nest pullF turn
      (moveL meet nest pullF turn (pushB a a (tri a b u) (tri a b v) h) (nest a b u a a))
      (nest a b v a a)))
/-- the pull behind: `[b b [u b c]]` is `[b [b u b] c]`; push in front, move, pull the middle twice -/
theorem pullBa (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pushF : ∀ a b u v : Word, Ap u v → Ap (tri a b u) (tri a b v))
    (pullM : ∀ u v a c : Word, Ap (tri a u c) (tri a v c) → Ap u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) (b c u v : Word) (h : Ap (tri u b c) (tri v b c)) :
    Ap u v :=
  pullM u v b b (pullM (tri b u b) (tri b v b) b c
    (moveR meet nest pullF turn
      (moveL meet nest pullF turn (pushF b b (tri u b c) (tri v b c) h)
        (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest b b u b c)))
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest b b v b c))))
/-- across a cube: if `[u q [q q w]] ~ [q q [q u' w]]` and `[v q [q q w]] ~ [q q [q v' w]]`, then `u # v` gives
`u' # v'` (push behind, move along the two ties, pull in front, pull the middle) -/
theorem conj (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pushB : ∀ a b u v : Word, Ap u v → Ap (tri u a b) (tri v a b))
    (pullM : ∀ u v a c : Word, Ap (tri a u c) (tri a v c) → Ap u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) (u v u' v' q w : Word) (h : Ap u v)
    (ku : K (tri u q (tri q q w)) (tri q q (tri q u' w)))
    (kv : K (tri v q (tri q q w)) (tri q q (tri q v' w))) : Ap u' v' :=
  pullM u' v' q w (pullFa meet nest pullF pushB pullM turn q q (tri q u' w) (tri q v' w)
    (moveR meet nest pullF turn (moveL meet nest pullF turn (pushB q (tri q q w) u v h) ku) kv))

section Letters
variable {F B T : Word}

/-- `B # F` from `T # F`: across the cube of `F`, the exchange `T F^3 ~ F^3 B` on the left, `F` kept on the right -/
theorem apBF (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pushB : ∀ a b u v : Word, Ap u v → Ap (tri u a b) (tri v a b))
    (pullM : ∀ u v a c : Word, Ap (tri a u c) (tri a v c) → Ap u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) (seed : Ap T F) : Ap B F :=
  conj meet nest pullF pushB pullM turn T F B F F F seed eTFB (Base6.refl meet nest pullF _)
/-- `T # B` from `T # F`: across the cube of `T` -/
theorem apTB (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pushB : ∀ a b u v : Word, Ap u v → Ap (tri u a b) (tri v a b))
    (pullM : ∀ u v a c : Word, Ap (tri a u c) (tri a v c) → Ap u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) (seed : Ap T F) : Ap T B :=
  conj meet nest pullF pushB pullM turn T F T B T T seed (Base6.refl meet nest pullF _) eFTB
/-- `F # T` from `T # F`: across the cube of `B`, the two exchanges `T B^3 ~ B^3 F` and `F B^3 ~ B^3 T` (no symmetry
of `Ap` is called by name; `asymm` gives the same pair in one step) -/
theorem apFT (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pushB : ∀ a b u v : Word, Ap u v → Ap (tri u a b) (tri v a b))
    (pullM : ∀ u v a c : Word, Ap (tri a u c) (tri a v c) → Ap u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) (seed : Ap T F) : Ap F T :=
  conj meet nest pullF pushB pullM turn T F F T B B seed eTBF eFBT
/-- `F # B` from `T # F`: `B # F`, then across the cube of `T` -/
theorem apFB (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pushB : ∀ a b u v : Word, Ap u v → Ap (tri u a b) (tri v a b))
    (pullM : ∀ u v a c : Word, Ap (tri a u c) (tri a v c) → Ap u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) (seed : Ap T F) : Ap F B :=
  conj meet nest pullF pushB pullM turn B F F B T T
    (apBF eTFB meet nest pullF pushB pullM turn seed) eBTF eFTB
/-- `B # T` from `T # F`: `B # F`, then across the cube of `B` -/
theorem apBT (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pushB : ∀ a b u v : Word, Ap u v → Ap (tri u a b) (tri v a b))
    (pullM : ∀ u v a c : Word, Ap (tri a u c) (tri a v c) → Ap u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) (seed : Ap T F) : Ap B T :=
  conj meet nest pullF pushB pullM turn B F B T B B
    (apBF eTFB meet nest pullF pushB pullM turn seed) (Base6.refl meet nest pullF _) eFBT
/-- a chain that moves along a tie: `T B B B B # B B B T B`, words that differ at more than one place (push `F # T`
in front, move the left side along the line `T B^3 B ~ B^3 F B`) -/
theorem sample5 (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pushF : ∀ a b u v : Word, Ap u v → Ap (tri a b u) (tri a b v))
    (pushB : ∀ a b u v : Word, Ap u v → Ap (tri u a b) (tri v a b))
    (pullM : ∀ u v a c : Word, Ap (tri a u c) (tri a v c) → Ap u v)
    (turn : ∀ a b c : Word, Ap a b → K a c → Ap b c) (seed : Ap T F) :
    Ap (tri T B (tri B B B)) (tri B B (tri B T B)) :=
  moveL meet nest pullF turn
    (pushF B B (tri B F B) (tri B T B)
      (pushM meet nest pullF pushF pushB pullM turn F T B B (asymm meet nest pullF turn seed)))
    (Base6.symm meet nest pullF eTBF)

end Letters
end Apart
end Tristar3

#print axioms Tristar3.Apart.asymm
#print axioms Tristar3.Apart.moveL
#print axioms Tristar3.Apart.moveR
#print axioms Tristar3.Apart.pushM
#print axioms Tristar3.Apart.pullFa
#print axioms Tristar3.Apart.pullBa
#print axioms Tristar3.Apart.conj
#print axioms Tristar3.Apart.apBF
#print axioms Tristar3.Apart.apTB
#print axioms Tristar3.Apart.apFT
#print axioms Tristar3.Apart.apFB
#print axioms Tristar3.Apart.apBT
#print axioms Tristar3.Apart.sample5
