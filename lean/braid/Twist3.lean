module

prelude
public import Posits3

/-!
# The tie `QTie`: what its rules give, and the shared square

Over `Posits3`, which defines the tie `QTie` with its rules P1 (the cube clauses) and P2 (the read-back of a pair of
words at either end). Every statement here is a theorem of those rules.

**What is derived.**
- The rules that follow from the others: `qback`, `qtrans`, the lift `qlift`, the congruence in the last place
  `qpush`, and `qetie`: the positive tie of `Tri3` is inside `QTie`.
- The shared square `x^6 ~ y^6 ~ z^6`, before every word (`square_xy`, `square_yz`) and after it (their duals
  `square_xy_back`, `square_yz_back`). Each is a finite chain: P1 ties `zzzz.x^6 W` to `zzzz.y^6 W` (and `xxxx.y^6 W`
  to `xxxx.z^6 W`), one clause at a time, and P2 takes off the pair `(z, zzz)` (or `(x, xxx)`). No normal form,
  induction, case analysis or elimination is used.

**Model-side.** That P1 alone leaves `x^6`, `y^6` and `z^6` in three classes, and the classes of the tie at each count,
are facts of the free model checked to a bound. They are not statements here.

Each chain is found by a breadth-first search over the cube clauses and checked by Lean. Under `prelude`, `#print axioms` empty. No statement here separates two words.
-/

@[expose] public section

namespace Tristar3

section
variable {x y z : Word}

/-! ## The rules that follow -/

theorem qback {a b : Word} (h : QTie x y z a b) : QTie x y z b a := qmeet h (qrefl a)

theorem qtrans {a b c : Word} (h : QTie x y z a b) (k : QTie x y z b c) : QTie x y z a c := qmeet (qback h) k

/-- the lift: `[[a b c] d e] ~ [a b [c d e]]` -/
theorem qlift (a b c d e : Word) : QTie x y z (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  qtrans (qN12 a b c d e) (qN23 a b c d e)

/-- congruence in the last place, with the first two kept -/
theorem qpush {a b u v : Word} (h : QTie x y z u v) : QTie x y z (Word.tri a b u) (Word.tri a b v) :=
  qcong (qrefl a) (qrefl b) h

/-- the positive tie is inside the tie -/
theorem qetie {u v : Word} (h : ETie u v) : QTie x y z u v :=
  h (QTie x y z) qrefl qmeet qcong qN12 qN23

/-! ## The shared square, read back -/

/-- `x^6 ~ y^6`: the shared square, read back from `zzzz.x^6 ~ zzzz.y^6`, before every word -/
theorem square_xy (W : Word) :
    QTie x y z (Word.tri x x (Word.tri x x (Word.tri x x W)))
      (Word.tri y y (Word.tri y y (Word.tri y y W))) :=
  qread (qtrans (qN23 z z z z (Word.tri x x (Word.tri x x (Word.tri x x W))))
    (qtrans (qback (qlift z z z z (Word.tri x x (Word.tri x x (Word.tri x x W)))))
    (qtrans (qback (qlift (Word.tri z z z) z x x (Word.tri x x (Word.tri x x W))))
    (qtrans (qcong (qB_zx z) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri z y z) z z x (Word.tri x x (Word.tri x x W)))
    (qtrans (qlift z y z z (Word.tri z x (Word.tri x x (Word.tri x x W))))
    (qtrans (qpush (qF_zx _))
    (qtrans (qback (qlift z y y z (Word.tri z z (Word.tri x x (Word.tri x x W)))))
    (qtrans (qback (qlift (Word.tri z y y) z z z (Word.tri x x (Word.tri x x W))))
    (qtrans (qback (qlift (Word.tri (Word.tri z y y) z z) z x x (Word.tri x x W)))
    (qtrans (qcong (qB_zx (Word.tri z y y)) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri z y y) y z) z z x (Word.tri x x W))
    (qtrans (qlift (Word.tri z y y) y z z (Word.tri z x (Word.tri x x W)))
    (qtrans (qlift z y y y (Word.tri z z (Word.tri z x (Word.tri x x W))))
    (qtrans (qpush (qpush (qpush (qback (qF_xy _)))))
    (qtrans (qback (qpush (qlift y y z z (Word.tri x x (Word.tri x y W)))))
    (qtrans (qback (qlift z y (Word.tri y y z) z (Word.tri x x (Word.tri x y W))))
    (qtrans (qback (qlift (Word.tri z y (Word.tri y y z)) z x x (Word.tri x y W)))
    (qtrans (qback (qlift (Word.tri (Word.tri z y (Word.tri y y z)) z x) x x y W))
    (qtrans (qcong (qback (qB_xy (Word.tri z y (Word.tri y y z)))) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri z y (Word.tri y y z)) x x) x y y W)
    (qtrans (qlift (Word.tri z y (Word.tri y y z)) x x x (Word.tri y y W))
    (qtrans (qlift z y (Word.tri y y z) x (Word.tri x x (Word.tri y y W)))
    (qtrans (qpush (qlift y y z x (Word.tri x x (Word.tri y y W))))
    (qtrans (qpush (qpush (qback (qF_xy _))))
    (qtrans (qback (qlift z y y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))
    (qtrans (qback (qlift (Word.tri z y y) y x x (Word.tri x y (Word.tri y y W))))
    (qtrans (qcong (qB_yx z) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri z z y) y y x (Word.tri x y (Word.tri y y W)))
    (qtrans (qlift z z y y (Word.tri y x (Word.tri x y (Word.tri y y W))))
    (qtrans (qpush (qF_yx _))
    (qtrans (qback (qlift z z z y (Word.tri y y (Word.tri x y (Word.tri y y W)))))
    (qtrans (qback (qlift (Word.tri z z z) y y y (Word.tri x y (Word.tri y y W))))
    (qtrans (qback (qlift (Word.tri (Word.tri z z z) y y) y x y (Word.tri y y W)))
    (qtrans (qcong (qB_yx (Word.tri z z z)) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri z z z) z y) y y y (Word.tri y y W))
    (qtrans (qlift (Word.tri z z z) z y y (Word.tri y y (Word.tri y y W)))
    (qtrans (qlift z z z z (Word.tri y y (Word.tri y y (Word.tri y y W))))
    (qback (qN23 z z z z (Word.tri y y (Word.tri y y (Word.tri y y W)))))))))))))))))))))))))))))))))))))))))))

/-- the dual of `square_xy` under the duality of the frame (every act read backwards, `x` and `z` exchanged), after
every word -/
theorem square_xy_back (W : Word) :
    QTie x y z (Word.tri (Word.tri (Word.tri W z z) z z) z z)
      (Word.tri (Word.tri (Word.tri W y y) y y) y y) :=
  qdaer (qtrans (qlift (Word.tri (Word.tri W z z) z z) z z (Word.tri x x x) x)
    (qtrans (qlift (Word.tri W z z) z z z (Word.tri z (Word.tri x x x) x))
    (qtrans (qlift W z z z (Word.tri z z (Word.tri z (Word.tri x x x) x)))
    (qtrans (qpush (qpush (qpush (qN23 z x x x x))))
    (qtrans (qpush (qpush (qF_zx _)))
    (qtrans (qback (qpush (qlift z z y z (Word.tri z z (Word.tri x x x)))))
    (qtrans (qback (qlift W z (Word.tri z z y) z (Word.tri z z (Word.tri x x x))))
    (qtrans (qback (qlift (Word.tri W z (Word.tri z z y)) z z z (Word.tri x x x)))
    (qtrans (qback (qlift (Word.tri (Word.tri W z (Word.tri z z y)) z z) z x x x))
    (qtrans (qcong (qB_zx (Word.tri W z (Word.tri z z y))) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri W z (Word.tri z z y)) y z) z z x x)
    (qtrans (qlift (Word.tri W z (Word.tri z z y)) y z z (Word.tri z x x))
    (qtrans (qlift W z (Word.tri z z y) y (Word.tri z z (Word.tri z x x)))
    (qtrans (qpush (qlift z z y y (Word.tri z z (Word.tri z x x))))
    (qtrans (qpush (qpush (qpush (qF_zx _))))
    (qtrans (qback (qlift W z z z (Word.tri y y (Word.tri y z (Word.tri z z x)))))
    (qtrans (qback (qlift (Word.tri W z z) z y y (Word.tri y z (Word.tri z z x))))
    (qtrans (qback (qlift (Word.tri (Word.tri W z z) z y) y y z (Word.tri z z x)))
    (qtrans (qcong (qback (qB_yx (Word.tri W z z))) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri W z z) y y) y x z (Word.tri z z x))
    (qtrans (qlift (Word.tri W z z) y y y (Word.tri x z (Word.tri z z x)))
    (qtrans (qlift W z z y (Word.tri y y (Word.tri x z (Word.tri z z x))))
    (qtrans (qpush (qback (qF_yx _)))
    (qtrans (qback (qlift W z y y (Word.tri y x (Word.tri x z (Word.tri z z x)))))
    (qtrans (qback (qlift (Word.tri W z y) y y x (Word.tri x z (Word.tri z z x))))
    (qtrans (qcong (qback (qB_yx W)) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri W y y) y x x (Word.tri x z (Word.tri z z x)))
    (qtrans (qlift W y y y (Word.tri x x (Word.tri x z (Word.tri z z x))))
    (qtrans (qpush (qpush (qF_xz _)))
    (qtrans (qback (qpush (qlift y y y x (Word.tri x x (Word.tri z z x)))))
    (qtrans (qback (qlift W y (Word.tri y y y) x (Word.tri x x (Word.tri z z x))))
    (qtrans (qback (qlift (Word.tri W y (Word.tri y y y)) x x x (Word.tri z z x)))
    (qtrans (qback (qlift (Word.tri (Word.tri W y (Word.tri y y y)) x x) x z z x))
    (qtrans (qcong (qB_xz (Word.tri W y (Word.tri y y y))) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri W y (Word.tri y y y)) y x) x x z x)
    (qtrans (qlift (Word.tri W y (Word.tri y y y)) y x x (Word.tri x z x))
    (qtrans (qlift W y (Word.tri y y y) y (Word.tri x x (Word.tri x z x)))
    (qtrans (qpush (qlift y y y y (Word.tri x x (Word.tri x z x))))
    (qtrans (qpush (qpush (qpush (qF_xz _))))
    (qtrans (qback (qpush (qpush (qpush (qN23 y x x x x)))))
    (qtrans (qback (qlift W y y y (Word.tri y y (Word.tri y (Word.tri x x x) x))))
    (qtrans (qback (qlift (Word.tri W y y) y y y (Word.tri y (Word.tri x x x) x)))
    (qback (qlift (Word.tri (Word.tri W y y) y y) y y (Word.tri x x x) x))))))))))))))))))))))))))))))))))))))))))))

/-- `y^6 ~ z^6`: the shared square, read back from `xxxx.y^6 ~ xxxx.z^6`, before every word -/
theorem square_yz (W : Word) :
    QTie x y z (Word.tri y y (Word.tri y y (Word.tri y y W)))
      (Word.tri z z (Word.tri z z (Word.tri z z W))) :=
  qread (qtrans (qN23 x x x x (Word.tri y y (Word.tri y y (Word.tri y y W))))
    (qtrans (qback (qlift x x x x (Word.tri y y (Word.tri y y (Word.tri y y W)))))
    (qtrans (qback (qlift (Word.tri x x x) x y y (Word.tri y y (Word.tri y y W))))
    (qtrans (qcong (qB_xy x) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri x z x) x x y (Word.tri y y (Word.tri y y W)))
    (qtrans (qlift x z x x (Word.tri x y (Word.tri y y (Word.tri y y W))))
    (qtrans (qpush (qF_xy _))
    (qtrans (qback (qlift x z z x (Word.tri x x (Word.tri y y (Word.tri y y W)))))
    (qtrans (qback (qlift (Word.tri x z z) x x x (Word.tri y y (Word.tri y y W))))
    (qtrans (qback (qlift (Word.tri (Word.tri x z z) x x) x y y (Word.tri y y W)))
    (qtrans (qcong (qB_xy (Word.tri x z z)) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri x z z) z x) x x y (Word.tri y y W))
    (qtrans (qlift (Word.tri x z z) z x x (Word.tri x y (Word.tri y y W)))
    (qtrans (qlift x z z z (Word.tri x x (Word.tri x y (Word.tri y y W))))
    (qtrans (qpush (qpush (qpush (qback (qF_yz _)))))
    (qtrans (qback (qpush (qlift z z x x (Word.tri y y (Word.tri y z W)))))
    (qtrans (qback (qlift x z (Word.tri z z x) x (Word.tri y y (Word.tri y z W))))
    (qtrans (qback (qlift (Word.tri x z (Word.tri z z x)) x y y (Word.tri y z W)))
    (qtrans (qback (qlift (Word.tri (Word.tri x z (Word.tri z z x)) x y) y y z W))
    (qtrans (qcong (qback (qB_yz (Word.tri x z (Word.tri z z x)))) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri x z (Word.tri z z x)) y y) y z z W)
    (qtrans (qlift (Word.tri x z (Word.tri z z x)) y y y (Word.tri z z W))
    (qtrans (qlift x z (Word.tri z z x) y (Word.tri y y (Word.tri z z W)))
    (qtrans (qpush (qlift z z x y (Word.tri y y (Word.tri z z W))))
    (qtrans (qpush (qpush (qback (qF_yz _))))
    (qtrans (qback (qlift x z z z (Word.tri y y (Word.tri y z (Word.tri z z W)))))
    (qtrans (qback (qlift (Word.tri x z z) z y y (Word.tri y z (Word.tri z z W))))
    (qtrans (qcong (qB_zy x) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri x x z) z z y (Word.tri y z (Word.tri z z W)))
    (qtrans (qlift x x z z (Word.tri z y (Word.tri y z (Word.tri z z W))))
    (qtrans (qpush (qF_zy _))
    (qtrans (qback (qlift x x x z (Word.tri z z (Word.tri y z (Word.tri z z W)))))
    (qtrans (qback (qlift (Word.tri x x x) z z z (Word.tri y z (Word.tri z z W))))
    (qtrans (qback (qlift (Word.tri (Word.tri x x x) z z) z y z (Word.tri z z W)))
    (qtrans (qcong (qB_zy (Word.tri x x x)) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri x x x) x z) z z z (Word.tri z z W))
    (qtrans (qlift (Word.tri x x x) x z z (Word.tri z z (Word.tri z z W)))
    (qtrans (qlift x x x x (Word.tri z z (Word.tri z z (Word.tri z z W))))
    (qback (qN23 x x x x (Word.tri z z (Word.tri z z (Word.tri z z W)))))))))))))))))))))))))))))))))))))))))))

/-- the dual of `square_yz` under the duality of the frame (every act read backwards, `x` and `z` exchanged), after
every word -/
theorem square_yz_back (W : Word) :
    QTie x y z (Word.tri (Word.tri (Word.tri W y y) y y) y y)
      (Word.tri (Word.tri (Word.tri W x x) x x) x x) :=
  qdaer (qtrans (qlift (Word.tri (Word.tri W y y) y y) y y (Word.tri z z z) z)
    (qtrans (qlift (Word.tri W y y) y y y (Word.tri y (Word.tri z z z) z))
    (qtrans (qlift W y y y (Word.tri y y (Word.tri y (Word.tri z z z) z)))
    (qtrans (qpush (qpush (qpush (qN23 y z z z z))))
    (qtrans (qpush (qpush (qF_yz _)))
    (qtrans (qback (qpush (qlift y y x y (Word.tri y y (Word.tri z z z)))))
    (qtrans (qback (qlift W y (Word.tri y y x) y (Word.tri y y (Word.tri z z z))))
    (qtrans (qback (qlift (Word.tri W y (Word.tri y y x)) y y y (Word.tri z z z)))
    (qtrans (qback (qlift (Word.tri (Word.tri W y (Word.tri y y x)) y y) y z z z))
    (qtrans (qcong (qB_yz (Word.tri W y (Word.tri y y x))) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri W y (Word.tri y y x)) x y) y y z z)
    (qtrans (qlift (Word.tri W y (Word.tri y y x)) x y y (Word.tri y z z))
    (qtrans (qlift W y (Word.tri y y x) x (Word.tri y y (Word.tri y z z)))
    (qtrans (qpush (qlift y y x x (Word.tri y y (Word.tri y z z))))
    (qtrans (qpush (qpush (qpush (qF_yz _))))
    (qtrans (qback (qlift W y y y (Word.tri x x (Word.tri x y (Word.tri y y z)))))
    (qtrans (qback (qlift (Word.tri W y y) y x x (Word.tri x y (Word.tri y y z))))
    (qtrans (qback (qlift (Word.tri (Word.tri W y y) y x) x x y (Word.tri y y z)))
    (qtrans (qcong (qback (qB_xz (Word.tri W y y))) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri W y y) x x) x z y (Word.tri y y z))
    (qtrans (qlift (Word.tri W y y) x x x (Word.tri z y (Word.tri y y z)))
    (qtrans (qlift W y y x (Word.tri x x (Word.tri z y (Word.tri y y z))))
    (qtrans (qpush (qback (qF_xz _)))
    (qtrans (qback (qlift W y x x (Word.tri x z (Word.tri z y (Word.tri y y z)))))
    (qtrans (qback (qlift (Word.tri W y x) x x z (Word.tri z y (Word.tri y y z))))
    (qtrans (qcong (qback (qB_xz W)) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri W x x) x z z (Word.tri z y (Word.tri y y z)))
    (qtrans (qlift W x x x (Word.tri z z (Word.tri z y (Word.tri y y z))))
    (qtrans (qpush (qpush (qF_zy _)))
    (qtrans (qback (qpush (qlift x x x z (Word.tri z z (Word.tri y y z)))))
    (qtrans (qback (qlift W x (Word.tri x x x) z (Word.tri z z (Word.tri y y z))))
    (qtrans (qback (qlift (Word.tri W x (Word.tri x x x)) z z z (Word.tri y y z)))
    (qtrans (qback (qlift (Word.tri (Word.tri W x (Word.tri x x x)) z z) z y y z))
    (qtrans (qcong (qB_zy (Word.tri W x (Word.tri x x x))) (qrefl _) (qrefl _))
    (qtrans (qlift (Word.tri (Word.tri W x (Word.tri x x x)) x z) z z y z)
    (qtrans (qlift (Word.tri W x (Word.tri x x x)) x z z (Word.tri z y z))
    (qtrans (qlift W x (Word.tri x x x) x (Word.tri z z (Word.tri z y z)))
    (qtrans (qpush (qlift x x x x (Word.tri z z (Word.tri z y z))))
    (qtrans (qpush (qpush (qpush (qF_zy _))))
    (qtrans (qback (qpush (qpush (qpush (qN23 x z z z z)))))
    (qtrans (qback (qlift W x x x (Word.tri x x (Word.tri x (Word.tri z z z) z))))
    (qtrans (qback (qlift (Word.tri W x x) x x x (Word.tri x (Word.tri z z z) z)))
    (qback (qlift (Word.tri (Word.tri W x x) x x) x x (Word.tri z z z) z))))))))))))))))))))))))))))))))))))))))))))

end

end Tristar3

#print axioms Tristar3.qback
#print axioms Tristar3.qtrans
#print axioms Tristar3.qlift
#print axioms Tristar3.qpush
#print axioms Tristar3.qetie
#print axioms Tristar3.square_xy
#print axioms Tristar3.square_xy_back
#print axioms Tristar3.square_yz
#print axioms Tristar3.square_yz_back
