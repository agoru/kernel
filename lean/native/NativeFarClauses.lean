module

prelude
public import NativeNesting

/-!
# The far clauses of six loads, with no cancellation

Let `a`, ..., `f` be six words, the loads of four TriStars, and let a relation hold the nestings at every word and, in
front of every word, four of the clauses of the gluing at these loads. Then the far pair `(a, c)` commutes at the cube of
`a` beside `b^4`: in front of every word, `bbbb.c.aaa.w ~ bbbb.aaa.c.w` (`far_front`), and behind every word,
`w.c.aaa.bbbb ~ w.aaa.c.bbbb` (`far_behind`). Each is nine clauses, read at places of the word, between nestings; no
cancellation is a premise. The six words are variables, so each theorem read at another order of them is the clause at
another far pair and another crossing load.

The clauses and the nestings are premises here.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3
namespace FarClauses

variable {Word : Type} {tri : Word → Word → Word → Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (nest12 : ∀ (a b c d e : Word), R (tri (tri a b c) d e) (tri a (tri b c d) e))
  (nest23 : ∀ (a b c d e : Word), R (tri a (tri b c d) e) (tri a b (tri c d e)))

include tie_refl tie_meet tie_cong nest12 nest23 in
/-- in front: `bbbb.c.aaa.w ~ bbbb.aaa.c.w`. The load `c` is carried round by the cubes of `a`, `b` and `e`:
`b.bbbc ~ b.fbbb`, three times `b.aaa ~ aaa.e`, `f.aaa ~ aaa.d`, `d.eee ~ eee.c`, and three times `aaa.e ~ b.aaa` -/
theorem far_front {a b c d e f : Word}
    (h1 : ∀ (w : Word), R (tri f b (tri b b w)) (tri b b (tri b c w)))
    (h2 : ∀ (w : Word), R (tri b a (tri a a w)) (tri a a (tri a e w)))
    (h3 : ∀ (w : Word), R (tri f a (tri a a w)) (tri a a (tri a d w)))
    (h4 : ∀ (w : Word), R (tri d e (tri e e w)) (tri e e (tri e c w)))
    (w : Word) :
    R (tri b b (tri (tri b b c) a (tri a a w)))
      (tri b b (tri (tri b b a) a (tri a c w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (nest23 b b (tri b b c) a (tri a a w))) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (nest23 b b b c a) (tie_back tie_refl tie_meet (h1 a))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (nest12 b f b (tri b b a) (tri a a w))) (tie_trans tie_refl tie_meet (nest23 (tri b f b) b b a
    (tri a a w)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (h2 w) (tie_back tie_refl tie_meet
    (nest23 a a a e w))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (nest23 (tri b f b) b a (tri a a e) w)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (h2 e)
    (tie_back tie_refl tie_meet (nest23 a a a e e))))) (tie_trans tie_refl tie_meet (nest12 b f b (tri a (tri a a e)
    e) w) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (nest23 f b a (tri a a e) e)) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (h2 e) (tie_back tie_refl tie_meet (nest23 a a a e e))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (nest12 f a (tri a a e) e e)) (Nesting.at1 tie_refl tie_cong (h3 e))))) (nest23 b (tri a a (tri
    a d e)) e e w))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (nest12 b a a (tri a d e) (tri e e w))) (nest23 (tri b a a) a d e (tri e e w)))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (h4 w)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (nest23 (tri b a a) a e e (tri e c w))) (nest12 b a a (tri a e e) (tri e c w))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (h2 e)))
    (tie_back tie_refl tie_meet (nest23 b (tri b a (tri a a e)) e c w))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (nest12 b a (tri a a e) e c) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (nest23 a a a e e) (tie_back tie_refl tie_meet (h2 e)))))) (tie_trans tie_refl
    tie_meet (nest23 b b (tri b a (tri a a e)) c w) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (nest12 b a (tri a a e) c w) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (nest23 a a a e c) (tie_back tie_refl tie_meet (h2 c))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (nest12 b b a (tri a a c) w)) (nest23 (tri b b a) a a c w)))))))))

include tie_refl tie_meet tie_cong nest12 nest23 in
/-- behind: `w.c.aaa.bbbb ~ w.aaa.c.bbbb`, by the clauses in front too, since each of them has a letter `b` behind it:
three times `aaa.b ~ e.aaa`, `c.eee ~ eee.d`, `d.aaa ~ aaa.f`, three times `e.aaa ~ aaa.b`, and `bbb.f ~ c.bbb` -/
theorem far_behind {a b c d e f : Word}
    (h1 : ∀ (w : Word), R (tri e a (tri a a w)) (tri a a (tri a b w)))
    (h2 : ∀ (w : Word), R (tri c e (tri e e w)) (tri e e (tri e d w)))
    (h3 : ∀ (w : Word), R (tri d a (tri a a w)) (tri a a (tri a f w)))
    (h4 : ∀ (w : Word), R (tri c b (tri b b w)) (tri b b (tri b f w)))
    (w : Word) :
    R (tri (tri w c a) (tri a a b) (tri b b b))
      (tri (tri w a a) (tri a c b) (tri b b b)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (nest12 w c a (tri a a b) (tri b b b)) (tie_back tie_refl tie_meet (nest23 w (tri c a (tri a a b)) b b b)))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (nest12 c a (tri a a b) b
    b) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (nest23 a a a b b) (tie_back tie_refl tie_meet (h1
    b)))))) (tie_trans tie_refl tie_meet (nest23 w c (tri e a (tri a a b)) b b) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (nest12 e a (tri a a b) b b) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (nest23 a a a b b) (tie_back tie_refl tie_meet (h1 b)))) (nest23 e e a (tri
    a a b) b))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (nest23 w c
    e e (tri a (tri a a b) b))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (nest23 a a a b b) (tie_back tie_refl tie_meet (h1 b)))) (tie_back tie_refl tie_meet (nest12 w c e e (tri
    e a (tri a a b)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (nest23 (tri w c e) e e a (tri a a
    b))) (tie_trans tie_refl tie_meet (nest12 w c e (tri e e a) (tri a a b)) (Nesting.at2 tie_refl tie_cong (h2
    a)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (nest12 w e e (tri e d a) (tri a a b))) (tie_trans tie_refl tie_meet (nest23 (tri w e e) e d a (tri a a
    b)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (h3 b) (tie_back tie_refl tie_meet (nest23 a a a f
    b)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (nest23 (tri w e e) e a (tri a a f) b))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (h1 f) (tie_back tie_refl
    tie_meet (nest23 a a a b f)))) (nest12 w e e (tri a (tri a a b) f) b)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (nest23 e e a (tri a a b) f)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (h1 b) (tie_back tie_refl tie_meet (nest23 a a a b b))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (nest12 e a (tri a a b) b f)) (Nesting.at1 tie_refl tie_cong (h1 b))))) (tie_trans tie_refl tie_meet
    (nest23 w (tri a a (tri a b b)) b f b) (tie_back tie_refl tie_meet (nest12 w a a (tri a b b) (tri b f b)))))
    (tie_trans tie_refl tie_meet (nest23 (tri w a a) a b b (tri b f b)) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (h4 b))) (tie_back tie_refl tie_meet (nest23 (tri w a a) a c b (tri
    b b b))))))))

end FarClauses
end Tristar3
