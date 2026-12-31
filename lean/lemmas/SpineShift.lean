module

prelude
public import SpineSix

/-! The place lemma, one per length of a row. A tie of a row of `2k`
words in front of one word is tied in front of every word (`tailL`, the tail of the length: the row regrouped
into a row of two words, `SpineSix.tail2`, and regrouped back), and holds one place further in (`shiftL`): the
row and the next word are regrouped into the middle place of `[a _ R]`, the tie is carried there, and regrouped
back. `SpineSix.tail4`, `tail6`, `shift4` and `shift6` are the instances at 4 and 6. Two rows of unequal
lengths `M` and `N` tied in front of one word are tied in front of every word (`tailM_N`: the rows regrouped into
rows of two words, or of none, `SpineSix.tail2` or `SpineSix.tail2_0`, and regrouped back). No axiom. -/

@[expose] public section

namespace Tristar3
namespace Spine
namespace Shift

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- a row of 8 words tied in front of one word is tied in front of every word -/
theorem tail8
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 t1)))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 t1))))) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 w)))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 w)))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))) (Spine.trans (Base6.refl meet nest pullF) meet (Spine.Six.tail2 carry pullF pullB meet nest (Spine.trans (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (Spine.trans (Base6.refl meet nest pullF) meet h (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))) w) (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF
  pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))

/-- a tie of a row of 8 words in front of one word holds one place further in, at every word -/
theorem shift8
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 t1)))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 t1))))) (a n R : Word) :
    K (tri a p1 (tri p2 p3 (tri p4 p5 (tri p6 p7 (tri p8 n R))))) (tri a q1 (tri q2 q3 (tri q4 q5 (tri q6 q7 (tri q8 n R))))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))) (Spine.trans (Base6.refl meet nest pullF) meet (carry _ _ a R (tail8 carry pullF pullB meet nest h n)) (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))

/-- a row of 10 words tied in front of one word is tied in front of every word -/
theorem tail10
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 t1))))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 t1)))))) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 w))))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 w))))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))) (Spine.trans (Base6.refl meet nest pullF) meet (Spine.Six.tail2 carry pullF pullB meet nest (Spine.trans (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))) (Spine.trans (Base6.refl meet nest pullF) meet h (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest
  pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))) w) (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))

/-- a tie of a row of 10 words in front of one word holds one place further in, at every word -/
theorem shift10
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 t1))))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 t1)))))) (a n R : Word) :
    K (tri a p1 (tri p2 p3 (tri p4 p5 (tri p6 p7 (tri p8 p9 (tri p10 n R)))))) (tri a q1 (tri q2 q3 (tri q4 q5 (tri q6 q7 (tri q8 q9 (tri q10 n R)))))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))) (Spine.trans (Base6.refl meet nest pullF) meet (carry _ _ a R (tail10 carry pullF pullB meet nest h n)) (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))))

/-- a row of 12 words tied in front of one word is tied in front of every word -/
theorem tail12
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 (tri p11 p12 t1)))))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 t1))))))) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 (tri p11 p12 w)))))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 w)))))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))) (Spine.trans (Base6.refl meet nest pullF) meet (Spine.Six.tail2 carry pullF pullB meet nest (Spine.trans (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest
  _ _ _ _ _))))))))) (Spine.trans (Base6.refl meet nest pullF) meet h (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))))) w) (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))))

/-- a tie of a row of 12 words in front of one word holds one place further in, at every word -/
theorem shift12
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 (tri p11 p12 t1)))))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 t1))))))) (a n R : Word) :
    K (tri a p1 (tri p2 p3 (tri p4 p5 (tri p6 p7 (tri p8 p9 (tri p10 p11 (tri p12 n R))))))) (tri a q1 (tri q2 q3 (tri q4 q5 (tri q6 q7 (tri q8 q9 (tri q10 q11 (tri q12 n R))))))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))))) (Spine.trans (Base6.refl meet nest pullF) meet (carry _ _ a R (tail12 carry pullF pullB meet nest h n)) (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF
  pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))))))

/-- a row of 4 words tied to a row of 0 in front of one word is tied to it in front of every word -/
theorem tail4_0
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 t1)) t1) (w : Word) :
    K (tri p1 p2 (tri p3 p4 w)) w :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Spine.Six.tail2_0 carry pullF pullB meet nest (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) h) w))

/-- a row of 6 words tied to a row of 0 in front of one word is tied to it in front of every word -/
theorem tail6_0
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 t1))) t1) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 w))) w :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Spine.Six.tail2_0 carry pullF pullB meet nest (Spine.trans (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) h) w))

/-- a row of 10 words tied to a row of 0 in front of one word is tied to it in front of every word -/
theorem tail10_0
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 t1))))) t1) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 w))))) w :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest (Spine.trans (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))) h) w))

/-- a row of 12 words tied to a row of 0 in front of one word is tied to it in front of every word -/
theorem tail12_0
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 (tri p11 p12 t1)))))) t1) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 (tri p11 p12 w)))))) w :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest (Spine.trans (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))))) h) w))

/-- a row of 2 words tied to a row of 6 in front of one word is tied to it in front of every word -/
theorem tail2_6
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 q1 q2 q3 q4 q5 q6 t1 : Word}
    (h : K (tri p1 p2 t1) (tri q1 q2 (tri q3 q4 (tri q5 q6 t1)))) (w : Word) :
    K (tri p1 p2 w) (tri q1 q2 (tri q3 q4 (tri q5 q6 w))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.Six.tail2 carry pullF pullB meet nest (Spine.trans (Base6.refl meet nest pullF) meet h (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) w) (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))

/-- a row of 4 words tied to a row of 12 in front of one word is tied to it in front of every word -/
theorem tail4_12
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 t1)) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 t1))))))) (w : Word) :
    K (tri p1 p2 (tri p3 p4 w)) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 w)))))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Spine.trans (Base6.refl meet nest pullF) meet (Spine.Six.tail2 carry pullF pullB meet nest (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Spine.trans (Base6.refl meet nest pullF) meet h (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))))) w) (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB
  meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))))

/-- a row of 6 words tied to a row of 18 in front of one word is tied to it in front of every word -/
theorem tail6_18
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 t1 : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 t1))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 (tri q13 q14 (tri q15 q16 (tri q17 q18 t1)))))))))) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 w))) (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 (tri q13 q14 (tri q15 q16 (tri q17 q18 w))))))))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Spine.trans (Base6.refl meet nest pullF) meet (Spine.Six.tail2 carry pullF pullB meet nest (Spine.trans (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Spine.trans (Base6.refl meet nest pullF) meet h (Spine.symm (Base6.refl meet nest pullF) meet (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF)
  meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))))))))))) w) (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))))))))))

end Shift
end Spine
end Tristar3
