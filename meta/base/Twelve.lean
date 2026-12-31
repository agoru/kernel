module

/-!
# The twelve laws of the prelude as one structure, and the eleven that the files here read

The files of this folder read the laws in an eleven-law form: compatibility in the middle place, cancellation in the two
outer places, the meet of two ties, one link of associativity, and the six cube clauses. The prelude
(`lean/prelude/Prelude.lean`) writes twelve: compatibility and cancellation in the middle place, symmetry,
transitivity, the two links, and the six clauses. `Twelve` is the prelude as one structure, each field the law of that
name word for word (`check.py` compares the two). Here each law of the one form is derived from the other, over any
sort of words, act and relation: `Twelve.meet`, `Twelve.pullF`, `Twelve.pullB` from the twelve, and `sym_of`,
`trans_of`, `pullM_of`, `tsen_of` from the eleven. So the two forms hold in the same models: `MetaTwelve` says it of
chains and derived rules, and `Least12` of the least relation.
-/

@[expose] public section

namespace Tristar3.Meta

/-- the twelve laws of the prelude, each field the law of that name word for word -/
structure Twelve {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop) : Prop where
  pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)
  pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v
  sym : ∀ a b : Word, K a b → K b a
  eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))
  eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))
  eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))
  eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))
  eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))
  eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))
  nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)
  tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e))
  trans : ∀ a b c : Word, K a b → K b c → K a c

/-! ## From the twelve to the eleven -/

namespace Twelve
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}

/-- two words tied to one word are tied -/
theorem meet (h : Twelve tri F B T K) (a b c : Word) (h1 : K a c) (h2 : K b c) : K a b :=
  h.trans _ _ _ h1 (h.sym _ _ h2)

/-- cancellation in the last place: the tie pushed between `a` and `a`, moved by the first link to `[[a a b] u a]`, and
`u` pulled from between -/
theorem pullF (h : Twelve tri F B T K) (a b u v : Word) (h1 : K (tri a b u) (tri a b v)) : K u v :=
  h.pullM (tri a a b) a u v (h.trans _ _ _ (h.nest a a b u a)
    (h.trans _ _ _ (h.pushM _ _ a a h1) (h.sym _ _ (h.nest a a b v a))))

/-- cancellation in the first place: the same read backwards, by the other link -/
theorem pullB (h : Twelve tri F B T K) (a b u v : Word) (h1 : K (tri u a b) (tri v a b)) : K u v :=
  h.pullM b (tri a b b) u v (h.trans _ _ _ (h.sym _ _ (h.tsen b u a b b))
    (h.trans _ _ _ (h.pushM _ _ b b h1) (h.tsen b v a b b)))

end Twelve

/-! ## From the eleven to the twelve -/

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- reflexivity, from the first link, the meet and cancellation in the last place -/
theorem refl_of (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (d : Word) : K d d :=
  pullF (tri d d d) d d d (meet _ _ _ (nest d d d d d) (nest d d d d d))

/-- symmetry -/
theorem sym_of (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a b : Word) (h : K a b) : K b a :=
  meet b a b (refl_of pullF meet nest b) h

/-- transitivity -/
theorem trans_of (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (a b c : Word) (h1 : K a b) (h2 : K b c) : K a c :=
  meet a c b h1 (sym_of pullF meet nest b c h2)

/-- cancellation in the middle place: the tie put between `a` and `a`, moved by the first link to `[[a a u] b a]`, and
cancelled along `b a` behind and `a a` in front -/
theorem pullM_of (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (a b u v : Word) (h : K (tri a u b) (tri a v b)) : K u v :=
  pullF a a u v (pullB b a _ _ (trans_of pullF meet nest _ _ _ (nest a a u b a)
    (trans_of pullF meet nest _ _ _ (pushM _ _ a a h) (sym_of pullF meet nest _ _ (nest a a v b a)))))

/-- the other link of associativity: both sides put in front of `a a`, where the first link moves the bracket, and
cancelled there -/
theorem tsen_of (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (a b l d e : Word) : K (tri a (tri b l d) e) (tri a b (tri l d e)) :=
  pullB a a _ _ (trans_of pullF meet nest _ _ _
    (trans_of pullF meet nest _ _ _ (nest a (tri b l d) e a a) (pushM _ _ a a (nest b l d e a)))
    (sym_of pullF meet nest _ _ (nest a b (tri l d e) a a)))

end

end Tristar3.Meta

#print axioms Tristar3.Meta.Twelve.meet
#print axioms Tristar3.Meta.Twelve.pullF
#print axioms Tristar3.Meta.Twelve.pullB
#print axioms Tristar3.Meta.refl_of
#print axioms Tristar3.Meta.sym_of
#print axioms Tristar3.Meta.trans_of
#print axioms Tristar3.Meta.pullM_of
#print axioms Tristar3.Meta.tsen_of
