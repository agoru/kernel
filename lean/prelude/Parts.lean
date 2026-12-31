module

prelude
public import Exchanges

/-! The lines of `Prelude.lean` that name no letter and those of `Nine.lean`, both ways. Four are lines of both: `sym`,
`trans`, `nest`, and the push between two words, `pushM` in `Prelude.lean` and `carry` in `Nine.lean`. First, over the
six of `Prelude.lean`: reflexivity (`refl_of`), the outer associativity (`glue_of`), the push into the last and into the
first place (`pushF_of`, `pushB_of`), and the two other letter-free lines of `Nine.lean`, `pullF_of` and `pullB_of`.
Each moves the outer word into the middle place by a nesting, where the act's lines hold. Then the two lines of
`Prelude.lean` that `Nine.lean` does not write and that name no letter, over the nine: `pullM_of` and `tsen_of`; the
three exchanges that the nine do not write are `eBTF`, `eFTB`, `eBFT` of `Exchanges.lean`, and so is the meet of the
eleven lines, `meet_of`, from `sym` and `trans`. So the twelve lines and the nine derive each other. Each a theorem with
no axiom. -/

@[expose] public section

namespace Tristar3
namespace PreludeLines

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- a word tied to itself: the nesting at `d` ties `[[d d d] d d]` to a word, read backwards and chained to itself, and
`d` is pulled from between `[d d d]` and `d` -/
theorem refl_of (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
    (sym : ∀ a b : Word, K a b → K b a)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (d : Word) :
    K d d :=
  pullM (tri d d d) d d d (trans _ _ _ (nest d d d d d) (sym _ _ (nest d d d d d)))
/-- the outer associativity: both its sides are tied to `[a [b l d] e]`, one by each nesting -/
theorem glue_of (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e)))
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (a b l d e : Word) :
    K (tri (tri a b l) d e) (tri a b (tri l d e)) :=
  trans _ _ _ (nest a b l d e) (tsen a b l d e)
/-- the push into the last place: `[a [a b u] a]` is tied to `[[a a b] u a]`, with `u` in the middle, by the nesting;
the tie, pushed there, is pulled from between `a` and `a` -/
theorem pushF_of (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
    (sym : ∀ a b : Word, K a b → K b a)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (a b u v : Word) (h : K u v) :
    K (tri a b u) (tri a b v) :=
  pullM a a _ _ (trans _ _ _ (sym _ _ (nest a a b u a))
    (trans _ _ _ (pushM u v (tri a a b) a h) (nest a a b v a)))
/-- the push into the first place: the same read backwards, by the nesting `tsen` -/
theorem pushB_of (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
    (sym : ∀ a b : Word, K a b → K b a)
    (tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e)))
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (a b u v : Word) (h : K u v) :
    K (tri u a b) (tri v a b) :=
  pullM b b _ _ (trans _ _ _ (tsen b u a b b)
    (trans _ _ _ (pushM u v b (tri a b b) h) (sym _ _ (tsen b v a b b))))
/-- the pull from the last place: the tie pushed between `a` and `a`, moved by the nesting to `[[a a b] u a]`, and `u`
pulled from between -/
theorem pullF_of (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
    (sym : ∀ a b : Word, K a b → K b a)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (a b u v : Word) (h : K (tri a b u) (tri a b v)) :
    K u v :=
  pullM (tri a a b) a u v (trans _ _ _ (nest a a b u a)
    (trans _ _ _ (pushM _ _ a a h) (sym _ _ (nest a a b v a))))
/-- the pull from the first place: the same read backwards, by the nesting `tsen` -/
theorem pullB_of (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
    (sym : ∀ a b : Word, K a b → K b a)
    (tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e)))
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (a b u v : Word) (h : K (tri u a b) (tri v a b)) :
    K u v :=
  pullM b (tri a b b) u v (trans _ _ _ (sym _ _ (tsen b u a b b))
    (trans _ _ _ (pushM _ _ b b h) (tsen b v a b b)))

/-- the pull from between two words, over the nine lines: the tie carried between `a` and `a`, nested to
`[[a a u] b a]`, pulled behind along `b a` and in front along `a a` -/
theorem pullM_of (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (sym : ∀ a b : Word, K a b → K b a)
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (a b u v : Word) (h : K (tri a u b) (tri a v b)) :
    K u v :=
  pullF a a u v (pullB b a _ _ (trans _ _ _ (nest a a u b a)
    (trans _ _ _ (carry _ _ a a h) (sym _ _ (nest a a v b a)))))
/-- the nesting read backwards, over the nine lines: the nest back, then the outer associativity (`Base6.glue_of`) -/
theorem tsen_of (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (sym : ∀ a b : Word, K a b → K b a)
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (a b l d e : Word) :
    K (tri a (tri b l d) e) (tri a b (tri l d e)) :=
  trans _ _ _ (sym _ _ (nest a b l d e)) (Base6.glue_of carry pullF pullB (meet_of sym trans) nest a b l d e)

end PreludeLines
end Tristar3

#print axioms Tristar3.PreludeLines.refl_of
#print axioms Tristar3.PreludeLines.glue_of
#print axioms Tristar3.PreludeLines.pushF_of
#print axioms Tristar3.PreludeLines.pushB_of
#print axioms Tristar3.PreludeLines.pullF_of
#print axioms Tristar3.PreludeLines.pullB_of
#print axioms Tristar3.PreludeLines.pullM_of
#print axioms Tristar3.PreludeLines.tsen_of
