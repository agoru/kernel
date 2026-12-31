module

prelude
public import NativeNesting

/-!
# The far clauses at the loads of the tetrahedral gluing

Any six words `a`, ..., `f`, with the four cube clauses at `a b e`, `a f d`, `e c d` and `b c f` as premises. The far pairs, two loads
that share no clause, are `(a, c)`, `(b, d)`, `(e, f)`. At each far pair `(l, m)`, in either order, and each other load
`k` (24 triples), with `tag` = `m lll _ k`:

| theorem | statement | rules |
|---|---|---|
| `bond4F_tag` | `kkkk.m.lll.w ~ kkkk.lll.m.w`, in front of every word | the clauses in front, the nesting |
| `bond4B_tag` | `w.m.lll.kkkk ~ w.lll.m.kkkk`, behind every word | the clauses in front, the nesting |
| `bond7_tag` | `kkk.m.lll ~ kkk.lll.m`, a word of seven letters | the clauses in front of `kk`, then the pull behind along `kk` |
| `bondF_tag` | `m.lll.w ~ lll.m.w`, in front of every word | `bond4F_tag`, then the pull in front along `kk` twice |
| `bondB_tag` | `w.m.lll ~ w.lll.m`, behind every word | `bond4B_tag`, then the pull behind along `kk` twice |

Each kind is one theorem at the far pair `(a, c)` and the load `f`: `front4`, `behind4` and `seven`, chains of nine clauses, `front`
and `behind`, which cancel the four letters `f` of the first two. The six loads are word variables, and a renaming that keeps the
four triples of loads brings `(a, c)` and `f` to any far pair `(m, l)` and load `k` across it; so each `bond` theorem is one of
these read at the loads renamed.

`Both` states `bond4B_tag`, `bond7_tag` and `bondB_tag` again with other rules as premises: the clauses that `front` takes, and the
pulls in front and behind along `kk`. Each is `front` read inside a word.
-/

public section

namespace Tristar3.CubeShell

variable {Word : Type} {tri : Word → Word → Word → Word}

/-! ## The tetrahedral gluing

Assumed: reflexivity, the meet and the congruence; the nesting at each of the six loads; at the tetrahedral gluing,
each TriStar's cube clauses at its own three loads in front of every word, `m.lll.w ~ lll.n.w` for each load `l`, each
other load `m` of the TriStar and `n` the third (24); the pull-back along each doubled load, in front and behind (12).
No clause is written behind a word, no square and no rule at a far pair. Every theorem names the rules its chain
applies: the `bond4*` and `bond7*` chains name no pull-back but `bond7*`'s one step behind.
-/

namespace Shell

section
variable {a b c d e f : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s p q : Word}, R s p → R s q → R p q)
  (tie_cong : ∀ {u u' t t' v v' : Word}, R u u' → R t t' → R v v' → R (tri u t v) (tri u' t' v'))
  (tie_N12_a : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 a) k3 k4) (tri k1 (tri k2 a k3) k4))
  (tie_N12_b : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 b) k3 k4) (tri k1 (tri k2 b k3) k4))
  (tie_N12_c : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 c) k3 k4) (tri k1 (tri k2 c k3) k4))
  (tie_N12_d : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 d) k3 k4) (tri k1 (tri k2 d k3) k4))
  (tie_N12_e : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 e) k3 k4) (tri k1 (tri k2 e k3) k4))
  (tie_N12_f : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 f) k3 k4) (tri k1 (tri k2 f k3) k4))
  (tie_N23_a : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 a k3) k4) (tri k1 k2 (tri a k3 k4)))
  (tie_N23_b : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 b k3) k4) (tri k1 k2 (tri b k3 k4)))
  (tie_N23_c : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 c k3) k4) (tri k1 k2 (tri c k3 k4)))
  (tie_N23_d : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 d k3) k4) (tri k1 k2 (tri d k3 k4)))
  (tie_N23_e : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 e k3) k4) (tri k1 k2 (tri e k3 k4)))
  (tie_N23_f : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 f k3) k4) (tri k1 k2 (tri f k3 k4)))
  (tie_F_baaa : ∀ (w : Word), R (tri b a (tri a a w)) (tri a a (tri a e w)))
  (tie_F_daaa : ∀ (w : Word), R (tri d a (tri a a w)) (tri a a (tri a f w)))
  (tie_F_eaaa : ∀ (w : Word), R (tri e a (tri a a w)) (tri a a (tri a b w)))
  (tie_F_faaa : ∀ (w : Word), R (tri f a (tri a a w)) (tri a a (tri a d w)))
  (tie_F_abbb : ∀ (w : Word), R (tri a b (tri b b w)) (tri b b (tri b e w)))
  (tie_F_cbbb : ∀ (w : Word), R (tri c b (tri b b w)) (tri b b (tri b f w)))
  (tie_F_ebbb : ∀ (w : Word), R (tri e b (tri b b w)) (tri b b (tri b a w)))
  (tie_F_fbbb : ∀ (w : Word), R (tri f b (tri b b w)) (tri b b (tri b c w)))
  (tie_F_bccc : ∀ (w : Word), R (tri b c (tri c c w)) (tri c c (tri c f w)))
  (tie_F_dccc : ∀ (w : Word), R (tri d c (tri c c w)) (tri c c (tri c e w)))
  (tie_F_eccc : ∀ (w : Word), R (tri e c (tri c c w)) (tri c c (tri c d w)))
  (tie_F_fccc : ∀ (w : Word), R (tri f c (tri c c w)) (tri c c (tri c b w)))
  (tie_F_addd : ∀ (w : Word), R (tri a d (tri d d w)) (tri d d (tri d f w)))
  (tie_F_cddd : ∀ (w : Word), R (tri c d (tri d d w)) (tri d d (tri d e w)))
  (tie_F_eddd : ∀ (w : Word), R (tri e d (tri d d w)) (tri d d (tri d c w)))
  (tie_F_fddd : ∀ (w : Word), R (tri f d (tri d d w)) (tri d d (tri d a w)))
  (tie_F_aeee : ∀ (w : Word), R (tri a e (tri e e w)) (tri e e (tri e b w)))
  (tie_F_beee : ∀ (w : Word), R (tri b e (tri e e w)) (tri e e (tri e a w)))
  (tie_F_ceee : ∀ (w : Word), R (tri c e (tri e e w)) (tri e e (tri e d w)))
  (tie_F_deee : ∀ (w : Word), R (tri d e (tri e e w)) (tri e e (tri e c w)))
  (tie_F_afff : ∀ (w : Word), R (tri a f (tri f f w)) (tri f f (tri f d w)))
  (tie_F_bfff : ∀ (w : Word), R (tri b f (tri f f w)) (tri f f (tri f c w)))
  (tie_F_cfff : ∀ (w : Word), R (tri c f (tri f f w)) (tri f f (tri f b w)))
  (tie_F_dfff : ∀ (w : Word), R (tri d f (tri f f w)) (tri f f (tri f a w)))
  (tie_pbF_a : ∀ {u v : Word}, R (tri a a u) (tri a a v) → R u v)
  (tie_pbF_b : ∀ {u v : Word}, R (tri b b u) (tri b b v) → R u v)
  (tie_pbF_c : ∀ {u v : Word}, R (tri c c u) (tri c c v) → R u v)
  (tie_pbF_d : ∀ {u v : Word}, R (tri d d u) (tri d d v) → R u v)
  (tie_pbF_e : ∀ {u v : Word}, R (tri e e u) (tri e e v) → R u v)
  (tie_pbF_f : ∀ {u v : Word}, R (tri f f u) (tri f f v) → R u v)
  (tie_pbB_a : ∀ {u v : Word}, R (tri u a a) (tri v a a) → R u v)
  (tie_pbB_b : ∀ {u v : Word}, R (tri u b b) (tri v b b) → R u v)
  (tie_pbB_c : ∀ {u v : Word}, R (tri u c c) (tri v c c) → R u v)
  (tie_pbB_d : ∀ {u v : Word}, R (tri u d d) (tri v d d) → R u v)
  (tie_pbB_e : ∀ {u v : Word}, R (tri u e e) (tri v e e) → R u v)
  (tie_pbB_f : ∀ {u v : Word}, R (tri u f f) (tri v f f) → R u v)

/-! ### At the far pair `(a, c)` and the load `f` -/

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb tie_F_dccc tie_F_fccc
  tie_F_dfff in
/-- in front of every word, beside four `f`. Nine clauses: `f.fff.a` from `d`, three times `f.ccc` to `ccc.b`, `d.ccc`
to `ccc.e`, `e.bbb` to `bbb.a`, three times `ccc.b` to `f.ccc` -/
theorem front4 (w : Word) :
    R (tri f f (tri f f (tri a c (tri c c w))))
      (tri f f (tri f f (tri c c (tri c a w)))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_a f f c (tri c c w)))) (tie_back tie_refl
    tie_meet (tie_N23_f f f (tri f a c) (tri c c w)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_F_dfff c))) (tie_trans tie_refl tie_meet (tie_N23_f f d (tri f f c) (tri c c w))
    (Nesting.at3 tie_refl tie_cong (tie_N23_f f f c (tri c c w)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_f f d f (tri f c (tri c c w)))) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_F_fccc w) (tie_back tie_refl tie_meet (tie_N23_c c c b w))))) (tie_trans
    tie_refl tie_meet (tie_N23_f f d f (tri c (tri c c b) w)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_c f f (tri c c b) w)) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_fccc b) (tie_back tie_refl tie_meet (tie_N23_c c c b b))))))
    (tie_back tie_refl tie_meet (tie_N23_f f d (tri c (tri c c b) b) w)))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_c d f (tri c c b) b)) (Nesting.at2 tie_refl
    tie_cong (tie_F_fccc b))) (tie_trans tie_refl tie_meet (tie_N23_c d c (tri c b b) b) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_N23_b c c b b)) (tie_F_dccc (tri b b b)))))) (tie_N23_c f c (tri c e (tri b b
    b)) w)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_e c c (tri b b b) w)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_c f c c (tri e (tri b b b) w))) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_b e b b w) (tie_trans tie_refl tie_meet (tie_F_ebbb w) (tie_back
    tie_refl tie_meet (tie_N23_b b b a w)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_c
    f c c (tri b (tri b b a) w)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_b c c (tri b b a) w))) (tie_back tie_refl tie_meet (tie_N23_c f c (tri c b (tri b b a)) w))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_fccc (tri b b a))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_b c c b a)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_c f c (tri c b
    b) a)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_fccc b)))
    (tie_N23_c f f (tri c c b) a))))) (tie_trans tie_refl tie_meet (tie_N23_f f f (tri c (tri c c b) a) w)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_c c c b a) (tie_back tie_refl tie_meet (tie_F_fccc a)))) (tie_trans tie_refl tie_meet (tie_N23_c
    f f (tri c c a) w) (Nesting.at3 tie_refl tie_cong (tie_N23_c c c a w))))))))))

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_abbb tie_F_bccc tie_F_eccc tie_F_afff in
/-- behind every word, beside four `f`, by nine clauses in front, each of them with a letter `f` behind it -/
theorem behind4 (w : Word) :
    R (tri (tri (tri (tri w a c) c c) f f) f f)
      (tri (tri (tri (tri w c c) c a) f f) f f) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_f (tri (tri w a c) c c) f f f) (tie_trans tie_refl tie_meet (tie_N12_c (tri w a c) c (tri f f f) f)
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_f c c f f))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_c w a (tri c (tri c f f) f) f) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_c a c (tri c f f) f)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_bccc f))) (tie_N23_c a b (tri c c f) f)))))
    (tie_trans tie_refl tie_meet (tie_N23_b w a (tri c (tri c c f) f) f) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_c c c f f) (tie_back
    tie_refl tie_meet (tie_F_bccc f)))) (tie_N23_c b b (tri c c f) f)))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_b w a b (tri c (tri c c f) f))) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_c c c f f) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_bccc f)) (tie_back tie_refl tie_meet (tie_N23_c b c c f)))))
    (tie_N23_b w a b (tri b (tri c c c) f)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_b b b (tri c c c) f))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_c b b c c)) (tie_back tie_refl tie_meet (tie_N12_c b b c c)))) (tie_N23_c b (tri b b c) c f))))
    (tie_back tie_refl tie_meet (tie_N23_b w a (tri b b c) (tri c c f)))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_F_abbb c)) (tie_N23_b w b (tri b e c) (tri c c f)))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_c b (tri b e c) c f)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_c b e c c) (tie_N23_c b e c c))) (tie_N23_e b b (tri c c
    c) f)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_b w b b (tri e (tri c c c) f)))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_c e c c f) (tie_trans tie_refl tie_meet
    (tie_F_eccc f) (tie_back tie_refl tie_meet (tie_N23_c c c d f))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N23_b w b b (tri c (tri c c d) f)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_c b b (tri c c d) f)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_bccc d) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_c c c f d)) (tie_back tie_refl tie_meet (tie_N12_c c c f d)))))
    (tie_back tie_refl tie_meet (tie_N12_f b (tri c c c) d f)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_c b c c f) (tie_trans tie_refl tie_meet (tie_F_bccc f) (tie_back
    tie_refl tie_meet (tie_N23_c c c f f))))) (tie_trans tie_refl tie_meet (tie_N12_f c (tri c c f) d f) (tie_N23_f c
    (tri c c f) d f)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_c w b (tri c c f) (tri f d
    f))) (Nesting.at2 tie_refl tie_cong (tie_F_bccc f))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_c w c (tri c f f) (tri f d f))) (tie_trans tie_refl tie_meet (tie_N23_f (tri
    w c c) c f (tri f d f)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_afff f))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_a (tri w c c) c f (tri f f
    f))) (tie_back tie_refl tie_meet (tie_N12_a (tri w c c) c f (tri f f f)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_f (tri (tri w c c) c a) f f f)) (tie_back tie_refl tie_meet (tie_N12_f (tri (tri w c c)
    c a) f f f)))))))

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_f tie_F_ebbb
  tie_F_dccc tie_F_fccc tie_F_dfff tie_pbB_f in
/-- seven letters: nine clauses in front of `ff`, then the pull behind along `ff` -/
theorem seven :
    R (tri f f (tri f a (tri c c c)))
      (tri f f (tri f c (tri c c a))) :=
  (tie_trans tie_refl tie_meet (tie_pbB_f (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_f f f a (tri c c c))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_c f (tri f f a) c c)) (tie_back tie_refl tie_meet (tie_N12_c f (tri
    f f a) c c))))) (tie_N12_c (tri f (tri f f a) c) c f f)) (tie_trans tie_refl tie_meet (tie_N12_c f (tri f f a)
    (tri c c f) f) (tie_N23_c f (tri f f a) (tri c c f) f))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N23_f f f a (tri c (tri c c f) f)) (tie_back tie_refl tie_meet (tie_F_dfff (tri c (tri c c f) f))))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_c f f (tri c c f) f)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_fccc f)
    (tie_back tie_refl tie_meet (tie_N23_c c c b f)))))) (tie_back tie_refl tie_meet (tie_N23_f d f (tri c (tri c c b)
    f) f))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_c
    f f (tri c c b) f)) (Nesting.at2 tie_refl tie_cong (tie_F_fccc b))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_c f c (tri c b b) f)) (tie_N23_b (tri f c c) c b f)))) (tie_back tie_refl tie_meet
    (tie_N12_c d (tri f c c) (tri b b f) f))) (tie_trans tie_refl tie_meet (tie_N23_b (tri d (tri f c c) c) b f f)
    (tie_N12_c d (tri f c c) b (tri b f f)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_c f c c b) (tie_trans tie_refl tie_meet (tie_N23_c f c c
    b) (tie_F_fccc b)))) (tie_back tie_refl tie_meet (tie_N12_c d c (tri c b b) (tri b f f)))) (tie_trans tie_refl
    tie_meet (tie_N23_b (tri d c c) c b (tri b f f)) (tie_N12_c d c c (tri b b (tri b f f))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_b b b f f))) (tie_N23_c d c c (tri b (tri b b f) f)))
    (tie_trans tie_refl tie_meet (tie_F_dccc (tri b (tri b b f) f)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_b c e (tri b b f) f)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_F_ebbb f)) (tie_N23_b c b (tri b a f) f)))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_fccc (tri b (tri b a f) f))) (tie_back tie_refl tie_meet
    (tie_N23_c f c c (tri b (tri b a f) f)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_c f c
    c (tri b (tri b a f) f))) (Nesting.at3 tie_refl tie_cong (tie_N23_a b b f f))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_b (tri f c c) c b
    (tri a f f))) (tie_N12_c f c (tri c b b) (tri a f f))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_F_fccc b))) (tie_N23_c f f (tri c c b) (tri a f f)))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_a c (tri c c b) f f)) (tie_back tie_refl tie_meet
    (tie_N12_a c (tri c c b) f f))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_c c c b a) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_fccc a)) (tie_back
    tie_refl tie_meet (tie_N23_c f c c a))))) (tie_N12_a f (tri c c c) f f)))) (tie_back tie_refl tie_meet (tie_N23_f
    f f (tri (tri c c c) a f) f))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_f f f (tri (tri c
    c c) a f) f)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_a (tri f f f) (tri c c c) f f))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_f f f (tri c c c) a) (tie_N23_f f f (tri c c
    c) a)))))))))) (Nesting.at3 tie_refl tie_cong (tie_N23_c f c c a)))

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb tie_F_dccc tie_F_fccc
  tie_F_dfff tie_pbF_f in
/-- in front of every word: `front4`, then the pull in front along `ff` twice -/
theorem front (w : Word) :
    R (tri a c (tri c c w))
      (tri c c (tri c a w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_f (tie_pbF_f (tie_trans tie_refl tie_meet (front4 tie_refl tie_meet tie_cong
    tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb tie_F_dccc tie_F_fccc tie_F_dfff w) (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_c c c a w))))))) (tie_N23_c
    c c a w))

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_abbb tie_F_bccc tie_F_eccc tie_F_afff tie_pbB_f in
/-- behind every word: `behind4`, then the pull behind along `ff` twice -/
theorem behind (w : Word) :
    R (tri (tri w a c) c c)
      (tri (tri w c c) c a) :=
  (tie_trans tie_refl tie_meet (tie_pbB_f (tie_pbB_f (tie_trans tie_refl tie_meet (behind4 tie_refl tie_meet tie_cong
    tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_abbb tie_F_bccc tie_F_eccc
    tie_F_afff w) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_N12_c w c c a)))))) (tie_back
    tie_refl tie_meet (tie_N12_c w c c a)))

/-! ### At each far pair and each load across it -/

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_ebbb tie_F_bccc tie_F_eccc
  tie_F_dfff in
/-- `b^4.a.ccc.w ~ b^4.ccc.a.w` -/
theorem bond4F_accc_b (w : Word) :
    R (tri b b (tri b b (tri a c (tri c c w))))
      (tri b b (tri b b (tri c c (tri c a w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_a tie_N23_f tie_N23_c tie_N23_d tie_N23_b tie_F_dfff tie_F_eccc
    tie_F_bccc tie_F_ebbb w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_abbb tie_F_dccc tie_F_fccc tie_F_afff in
/-- `w.a.ccc.b^4 ~ w.ccc.a.b^4` -/
theorem bond4B_accc_b (w : Word) :
    R (tri (tri (tri (tri w a c) c c) b b) b b)
      (tri (tri (tri (tri w c c) c a) b b) b b) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_b tie_N23_a tie_N23_f tie_N23_c tie_N23_d tie_N23_b
    tie_F_afff tie_F_fccc tie_F_dccc tie_F_abbb w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_f tie_F_ebbb
  tie_F_bccc tie_F_eccc tie_F_dfff tie_pbB_b in
/-- `bbb.a.ccc ~ bbb.ccc.a` -/
theorem bond7_accc_b :
    R (tri b b (tri b a (tri c c c)))
      (tri b b (tri b c (tri c c a))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_b tie_N23_a tie_N23_f tie_N23_c tie_N23_b tie_F_dfff
    tie_F_eccc tie_F_bccc tie_F_ebbb tie_pbB_b)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_ebbb tie_F_bccc tie_F_eccc
  tie_F_dfff tie_pbF_b in
/-- `a.ccc.w ~ ccc.a.w` -/
theorem bondF_accc_b (w : Word) :
    R (tri a c (tri c c w))
      (tri c c (tri c a w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_a tie_N23_f tie_N23_c tie_N23_d tie_N23_b tie_F_dfff tie_F_eccc tie_F_bccc
    tie_F_ebbb tie_pbF_b w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_abbb tie_F_dccc tie_F_fccc tie_F_afff tie_pbB_b in
/-- `w.a.ccc ~ w.ccc.a` -/
theorem bondB_accc_b (w : Word) :
    R (tri (tri w a c) c c)
      (tri (tri w c c) c a) :=
  (behind tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_b tie_N23_a tie_N23_f tie_N23_c tie_N23_d tie_N23_b
    tie_F_afff tie_F_fccc tie_F_dccc tie_F_abbb tie_pbB_b w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_fccc tie_F_fddd
  tie_F_beee in
/-- `d^4.a.ccc.w ~ d^4.ccc.a.w` -/
theorem bond4F_accc_d (w : Word) :
    R (tri d d (tri d d (tri a c (tri c c w))))
      (tri d d (tri d d (tri c c (tri c a w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_a tie_N23_e tie_N23_c tie_N23_b tie_N23_d tie_F_beee tie_F_fccc
    tie_F_dccc tie_F_fddd w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_bccc tie_F_eccc tie_F_addd tie_F_aeee in
/-- `w.a.ccc.d^4 ~ w.ccc.a.d^4` -/
theorem bond4B_accc_d (w : Word) :
    R (tri (tri (tri (tri w a c) c c) d d) d d)
      (tri (tri (tri (tri w c c) c a) d d) d d) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_e tie_N23_c tie_N23_b tie_N23_d
    tie_F_aeee tie_F_eccc tie_F_bccc tie_F_addd w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_F_dccc
  tie_F_fccc tie_F_fddd tie_F_beee tie_pbB_d in
/-- `ddd.a.ccc ~ ddd.ccc.a` -/
theorem bond7_accc_d :
    R (tri d d (tri d a (tri c c c)))
      (tri d d (tri d c (tri c c a))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_e tie_N23_c tie_N23_d tie_F_beee
    tie_F_fccc tie_F_dccc tie_F_fddd tie_pbB_d)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_fccc tie_F_fddd
  tie_F_beee tie_pbF_d in
/-- `a.ccc.w ~ ccc.a.w` -/
theorem bondF_accc_d (w : Word) :
    R (tri a c (tri c c w))
      (tri c c (tri c a w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_a tie_N23_e tie_N23_c tie_N23_b tie_N23_d tie_F_beee tie_F_fccc tie_F_dccc
    tie_F_fddd tie_pbF_d w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_bccc tie_F_eccc tie_F_addd tie_F_aeee tie_pbB_d in
/-- `w.a.ccc ~ w.ccc.a` -/
theorem bondB_accc_d (w : Word) :
    R (tri (tri w a c) c c)
      (tri (tri w c c) c a) :=
  (behind tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_e tie_N23_c tie_N23_b tie_N23_d
    tie_F_aeee tie_F_eccc tie_F_bccc tie_F_addd tie_pbB_d w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc tie_F_eccc tie_F_fddd
  tie_F_beee in
/-- `e^4.a.ccc.w ~ e^4.ccc.a.w` -/
theorem bond4F_accc_e (w : Word) :
    R (tri e e (tri e e (tri a c (tri c c w))))
      (tri e e (tri e e (tri c c (tri c a w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_c tie_N23_f tie_N23_e tie_F_fddd tie_F_bccc
    tie_F_eccc tie_F_beee w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_dccc tie_F_fccc tie_F_addd tie_F_aeee in
/-- `w.a.ccc.e^4 ~ w.ccc.a.e^4` -/
theorem bond4B_accc_e (w : Word) :
    R (tri (tri (tri (tri w a c) c c) e e) e e)
      (tri (tri (tri (tri w c c) c a) e e) e e) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_d tie_N23_c tie_N23_f tie_N23_e
    tie_F_addd tie_F_dccc tie_F_fccc tie_F_aeee w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_F_bccc
  tie_F_eccc tie_F_fddd tie_F_beee tie_pbB_e in
/-- `eee.a.ccc ~ eee.ccc.a` -/
theorem bond7_accc_e :
    R (tri e e (tri e a (tri c c c)))
      (tri e e (tri e c (tri c c a))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_d tie_N23_c tie_N23_e tie_F_fddd
    tie_F_bccc tie_F_eccc tie_F_beee tie_pbB_e)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc tie_F_eccc tie_F_fddd
  tie_F_beee tie_pbF_e in
/-- `a.ccc.w ~ ccc.a.w` -/
theorem bondF_accc_e (w : Word) :
    R (tri a c (tri c c w))
      (tri c c (tri c a w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_c tie_N23_f tie_N23_e tie_F_fddd tie_F_bccc tie_F_eccc
    tie_F_beee tie_pbF_e w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_dccc tie_F_fccc tie_F_addd tie_F_aeee tie_pbB_e in
/-- `w.a.ccc ~ w.ccc.a` -/
theorem bondB_accc_e (w : Word) :
    R (tri (tri w a c) c c)
      (tri (tri w c c) c a) :=
  (behind tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_d tie_N23_c tie_N23_f tie_N23_e
    tie_F_addd tie_F_dccc tie_F_fccc tie_F_aeee tie_pbB_e w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb tie_F_dccc tie_F_fccc
  tie_F_dfff in
/-- `f^4.a.ccc.w ~ f^4.ccc.a.w` -/
theorem bond4F_accc_f (w : Word) :
    R (tri f f (tri f f (tri a c (tri c c w))))
      (tri f f (tri f f (tri c c (tri c a w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb tie_F_dccc
    tie_F_fccc tie_F_dfff w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_abbb tie_F_bccc tie_F_eccc tie_F_afff in
/-- `w.a.ccc.f^4 ~ w.ccc.a.f^4` -/
theorem bond4B_accc_f (w : Word) :
    R (tri (tri (tri (tri w a c) c c) f f) f f)
      (tri (tri (tri (tri w c c) c a) f f) f f) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
    tie_F_abbb tie_F_bccc tie_F_eccc tie_F_afff w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_f tie_F_ebbb
  tie_F_dccc tie_F_fccc tie_F_dfff tie_pbB_f in
/-- `fff.a.ccc ~ fff.ccc.a` -/
theorem bond7_accc_f :
    R (tri f f (tri f a (tri c c c)))
      (tri f f (tri f c (tri c c a))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_f tie_F_ebbb
    tie_F_dccc tie_F_fccc tie_F_dfff tie_pbB_f)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb tie_F_dccc tie_F_fccc
  tie_F_dfff tie_pbF_f in
/-- `a.ccc.w ~ ccc.a.w` -/
theorem bondF_accc_f (w : Word) :
    R (tri a c (tri c c w))
      (tri c c (tri c a w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb tie_F_dccc tie_F_fccc
    tie_F_dfff tie_pbF_f w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_abbb tie_F_bccc tie_F_eccc tie_F_afff tie_pbB_f in
/-- `w.a.ccc ~ w.ccc.a` -/
theorem bondB_accc_f (w : Word) :
    R (tri (tri w a c) c c)
      (tri (tri w c c) c a) :=
  (behind tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
    tie_F_abbb tie_F_bccc tie_F_eccc tie_F_afff tie_pbB_f w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_eaaa tie_F_addd tie_F_eddd
  tie_F_cfff in
/-- `a^4.b.ddd.w ~ a^4.ddd.b.w` -/
theorem bond4F_bddd_a (w : Word) :
    R (tri a a (tri a a (tri b d (tri d d w))))
      (tri a a (tri a a (tri d d (tri d b w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_b tie_N23_f tie_N23_d tie_N23_c tie_N23_a tie_F_cfff tie_F_eddd
    tie_F_addd tie_F_eaaa w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_baaa tie_F_cddd tie_F_fddd tie_F_bfff in
/-- `w.b.ddd.a^4 ~ w.ddd.b.a^4` -/
theorem bond4B_bddd_a (w : Word) :
    R (tri (tri (tri (tri w b d) d d) a a) a a)
      (tri (tri (tri (tri w d d) d b) a a) a a) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_a tie_N23_b tie_N23_f tie_N23_d tie_N23_c tie_N23_a
    tie_F_bfff tie_F_fddd tie_F_cddd tie_F_baaa w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_d tie_N23_f tie_F_eaaa
  tie_F_addd tie_F_eddd tie_F_cfff tie_pbB_a in
/-- `aaa.b.ddd ~ aaa.ddd.b` -/
theorem bond7_bddd_a :
    R (tri a a (tri a b (tri d d d)))
      (tri a a (tri a d (tri d d b))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_a tie_N23_b tie_N23_f tie_N23_d tie_N23_a tie_F_cfff
    tie_F_eddd tie_F_addd tie_F_eaaa tie_pbB_a)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_eaaa tie_F_addd tie_F_eddd
  tie_F_cfff tie_pbF_a in
/-- `b.ddd.w ~ ddd.b.w` -/
theorem bondF_bddd_a (w : Word) :
    R (tri b d (tri d d w))
      (tri d d (tri d b w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_b tie_N23_f tie_N23_d tie_N23_c tie_N23_a tie_F_cfff tie_F_eddd tie_F_addd
    tie_F_eaaa tie_pbF_a w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_baaa tie_F_cddd tie_F_fddd tie_F_bfff tie_pbB_a in
/-- `w.b.ddd ~ w.ddd.b` -/
theorem bondB_bddd_a (w : Word) :
    R (tri (tri w b d) d d)
      (tri (tri w d d) d b) :=
  (behind tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_a tie_N23_b tie_N23_f tie_N23_d tie_N23_c tie_N23_a
    tie_F_bfff tie_F_fddd tie_F_cddd tie_F_baaa tie_pbB_a w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_fccc tie_F_cddd tie_F_fddd
  tie_F_aeee in
/-- `c^4.b.ddd.w ~ c^4.ddd.b.w` -/
theorem bond4F_bddd_c (w : Word) :
    R (tri c c (tri c c (tri b d (tri d d w))))
      (tri c c (tri c c (tri d d (tri d b w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_b tie_N23_e tie_N23_d tie_N23_a tie_N23_c tie_F_aeee tie_F_fddd
    tie_F_cddd tie_F_fccc w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_bccc tie_F_addd tie_F_eddd tie_F_beee in
/-- `w.b.ddd.c^4 ~ w.ddd.b.c^4` -/
theorem bond4B_bddd_c (w : Word) :
    R (tri (tri (tri (tri w b d) d d) c c) c c)
      (tri (tri (tri (tri w d d) d b) c c) c c) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_c tie_N23_b tie_N23_e tie_N23_d tie_N23_a tie_N23_c
    tie_F_beee tie_F_eddd tie_F_addd tie_F_bccc w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_fccc
  tie_F_cddd tie_F_fddd tie_F_aeee tie_pbB_c in
/-- `ccc.b.ddd ~ ccc.ddd.b` -/
theorem bond7_bddd_c :
    R (tri c c (tri c b (tri d d d)))
      (tri c c (tri c d (tri d d b))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_c tie_N23_b tie_N23_e tie_N23_d tie_N23_c tie_F_aeee
    tie_F_fddd tie_F_cddd tie_F_fccc tie_pbB_c)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_fccc tie_F_cddd tie_F_fddd
  tie_F_aeee tie_pbF_c in
/-- `b.ddd.w ~ ddd.b.w` -/
theorem bondF_bddd_c (w : Word) :
    R (tri b d (tri d d w))
      (tri d d (tri d b w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_b tie_N23_e tie_N23_d tie_N23_a tie_N23_c tie_F_aeee tie_F_fddd tie_F_cddd
    tie_F_fccc tie_pbF_c w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_bccc tie_F_addd tie_F_eddd tie_F_beee tie_pbB_c in
/-- `w.b.ddd ~ w.ddd.b` -/
theorem bondB_bddd_c (w : Word) :
    R (tri (tri w b d) d d)
      (tri (tri w d d) d b) :=
  (behind tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_c tie_N23_b tie_N23_e tie_N23_d tie_N23_a tie_N23_c
    tie_F_beee tie_F_eddd tie_F_addd tie_F_bccc tie_pbB_c w)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_fccc tie_F_addd tie_F_eddd
  tie_F_aeee in
/-- `e^4.b.ddd.w ~ e^4.ddd.b.w` -/
theorem bond4F_bddd_e (w : Word) :
    R (tri e e (tri e e (tri b d (tri d d w))))
      (tri e e (tri e e (tri d d (tri d b w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_N23_e tie_F_fccc tie_F_addd
    tie_F_eddd tie_F_aeee w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_bccc tie_F_cddd tie_F_fddd tie_F_beee in
/-- `w.b.ddd.e^4 ~ w.ddd.b.e^4` -/
theorem bond4B_bddd_e (w : Word) :
    R (tri (tri (tri (tri w b d) d d) e e) e e)
      (tri (tri (tri (tri w d d) d b) e e) e e) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_N23_e
    tie_F_bccc tie_F_cddd tie_F_fddd tie_F_beee w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_fccc
  tie_F_addd tie_F_eddd tie_F_aeee tie_pbB_e in
/-- `eee.b.ddd ~ eee.ddd.b` -/
theorem bond7_bddd_e :
    R (tri e e (tri e b (tri d d d)))
      (tri e e (tri e d (tri d d b))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_fccc
    tie_F_addd tie_F_eddd tie_F_aeee tie_pbB_e)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_fccc tie_F_addd tie_F_eddd
  tie_F_aeee tie_pbF_e in
/-- `b.ddd.w ~ ddd.b.w` -/
theorem bondF_bddd_e (w : Word) :
    R (tri b d (tri d d w))
      (tri d d (tri d b w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_N23_e tie_F_fccc tie_F_addd tie_F_eddd
    tie_F_aeee tie_pbF_e w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_bccc tie_F_cddd tie_F_fddd tie_F_beee tie_pbB_e in
/-- `w.b.ddd ~ w.ddd.b` -/
theorem bondB_bddd_e (w : Word) :
    R (tri (tri w b d) d d)
      (tri (tri w d d) d b) :=
  (behind tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_N23_e
    tie_F_bccc tie_F_cddd tie_F_fddd tie_F_beee tie_pbB_e w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_eaaa tie_F_cddd tie_F_fddd
  tie_F_cfff in
/-- `f^4.b.ddd.w ~ f^4.ddd.b.w` -/
theorem bond4F_bddd_f (w : Word) :
    R (tri f f (tri f f (tri b d (tri d d w))))
      (tri f f (tri f f (tri d d (tri d b w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_b tie_N23_a tie_N23_d tie_N23_e tie_N23_f tie_F_eaaa tie_F_cddd
    tie_F_fddd tie_F_cfff w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_baaa tie_F_addd tie_F_eddd tie_F_bfff in
/-- `w.b.ddd.f^4 ~ w.ddd.b.f^4` -/
theorem bond4B_bddd_f (w : Word) :
    R (tri (tri (tri (tri w b d) d d) f f) f f)
      (tri (tri (tri (tri w d d) d b) f f) f f) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_b tie_N23_a tie_N23_d tie_N23_e tie_N23_f
    tie_F_baaa tie_F_addd tie_F_eddd tie_F_bfff w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_f tie_F_eaaa
  tie_F_cddd tie_F_fddd tie_F_cfff tie_pbB_f in
/-- `fff.b.ddd ~ fff.ddd.b` -/
theorem bond7_bddd_f :
    R (tri f f (tri f b (tri d d d)))
      (tri f f (tri f d (tri d d b))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_b tie_N23_a tie_N23_d tie_N23_f tie_F_eaaa
    tie_F_cddd tie_F_fddd tie_F_cfff tie_pbB_f)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_eaaa tie_F_cddd tie_F_fddd
  tie_F_cfff tie_pbF_f in
/-- `b.ddd.w ~ ddd.b.w` -/
theorem bondF_bddd_f (w : Word) :
    R (tri b d (tri d d w))
      (tri d d (tri d b w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_b tie_N23_a tie_N23_d tie_N23_e tie_N23_f tie_F_eaaa tie_F_cddd tie_F_fddd
    tie_F_cfff tie_pbF_f w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_baaa tie_F_addd tie_F_eddd tie_F_bfff tie_pbB_f in
/-- `w.b.ddd ~ w.ddd.b` -/
theorem bondB_bddd_f (w : Word) :
    R (tri (tri w b d) d d)
      (tri (tri w d d) d b) :=
  (behind tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_b tie_N23_a tie_N23_d tie_N23_e tie_N23_f
    tie_F_baaa tie_F_addd tie_F_eddd tie_F_bfff tie_pbB_f w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_baaa tie_F_faaa tie_F_fbbb
  tie_F_deee in
/-- `b^4.c.aaa.w ~ b^4.aaa.c.w` -/
theorem bond4F_caaa_b (w : Word) :
    R (tri b b (tri b b (tri c a (tri a a w))))
      (tri b b (tri b b (tri a a (tri a c w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_c tie_N23_e tie_N23_a tie_N23_d tie_N23_b tie_F_deee tie_F_faaa
    tie_F_baaa tie_F_fbbb w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_daaa tie_F_eaaa tie_F_cbbb tie_F_ceee in
/-- `w.c.aaa.b^4 ~ w.aaa.c.b^4` -/
theorem bond4B_caaa_b (w : Word) :
    R (tri (tri (tri (tri w c a) a a) b b) b b)
      (tri (tri (tri (tri w a a) a c) b b) b b) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_b tie_N23_c tie_N23_e tie_N23_a tie_N23_d tie_N23_b
    tie_F_ceee tie_F_eaaa tie_F_daaa tie_F_cbbb w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_F_baaa
  tie_F_faaa tie_F_fbbb tie_F_deee tie_pbB_b in
/-- `bbb.c.aaa ~ bbb.aaa.c` -/
theorem bond7_caaa_b :
    R (tri b b (tri b c (tri a a a)))
      (tri b b (tri b a (tri a a c))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_b tie_N23_c tie_N23_e tie_N23_a tie_N23_b tie_F_deee
    tie_F_faaa tie_F_baaa tie_F_fbbb tie_pbB_b)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_baaa tie_F_faaa tie_F_fbbb
  tie_F_deee tie_pbF_b in
/-- `c.aaa.w ~ aaa.c.w` -/
theorem bondF_caaa_b (w : Word) :
    R (tri c a (tri a a w))
      (tri a a (tri a c w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_c tie_N23_e tie_N23_a tie_N23_d tie_N23_b tie_F_deee tie_F_faaa tie_F_baaa
    tie_F_fbbb tie_pbF_b w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_daaa tie_F_eaaa tie_F_cbbb tie_F_ceee tie_pbB_b in
/-- `w.c.aaa ~ w.aaa.c` -/
theorem bondB_caaa_b (w : Word) :
    R (tri (tri w c a) a a)
      (tri (tri w a a) a c) :=
  (behind tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_b tie_N23_c tie_N23_e tie_N23_a tie_N23_d tie_N23_b
    tie_F_ceee tie_F_eaaa tie_F_daaa tie_F_cbbb tie_pbB_b w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_daaa tie_F_eaaa tie_F_eddd
  tie_F_bfff in
/-- `d^4.c.aaa.w ~ d^4.aaa.c.w` -/
theorem bond4F_caaa_d (w : Word) :
    R (tri d d (tri d d (tri c a (tri a a w))))
      (tri d d (tri d d (tri a a (tri a c w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_c tie_N23_f tie_N23_a tie_N23_b tie_N23_d tie_F_bfff tie_F_eaaa
    tie_F_daaa tie_F_eddd w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_baaa tie_F_faaa tie_F_cddd tie_F_cfff in
/-- `w.c.aaa.d^4 ~ w.aaa.c.d^4` -/
theorem bond4B_caaa_d (w : Word) :
    R (tri (tri (tri (tri w c a) a a) d d) d d)
      (tri (tri (tri (tri w a a) a c) d d) d d) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_d tie_N23_c tie_N23_f tie_N23_a tie_N23_b tie_N23_d
    tie_F_cfff tie_F_faaa tie_F_baaa tie_F_cddd w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_c tie_N23_d tie_N23_f tie_F_daaa
  tie_F_eaaa tie_F_eddd tie_F_bfff tie_pbB_d in
/-- `ddd.c.aaa ~ ddd.aaa.c` -/
theorem bond7_caaa_d :
    R (tri d d (tri d c (tri a a a)))
      (tri d d (tri d a (tri a a c))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_d tie_N23_c tie_N23_f tie_N23_a tie_N23_d tie_F_bfff
    tie_F_eaaa tie_F_daaa tie_F_eddd tie_pbB_d)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_daaa tie_F_eaaa tie_F_eddd
  tie_F_bfff tie_pbF_d in
/-- `c.aaa.w ~ aaa.c.w` -/
theorem bondF_caaa_d (w : Word) :
    R (tri c a (tri a a w))
      (tri a a (tri a c w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_c tie_N23_f tie_N23_a tie_N23_b tie_N23_d tie_F_bfff tie_F_eaaa tie_F_daaa
    tie_F_eddd tie_pbF_d w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_baaa tie_F_faaa tie_F_cddd tie_F_cfff tie_pbB_d in
/-- `w.c.aaa ~ w.aaa.c` -/
theorem bondB_caaa_d (w : Word) :
    R (tri (tri w c a) a a)
      (tri (tri w a a) a c) :=
  (behind tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_d tie_N23_c tie_N23_f tie_N23_a tie_N23_b tie_N23_d
    tie_F_cfff tie_F_faaa tie_F_baaa tie_F_cddd tie_pbB_d w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_daaa tie_F_eaaa tie_F_fbbb
  tie_F_deee in
/-- `e^4.c.aaa.w ~ e^4.aaa.c.w` -/
theorem bond4F_caaa_e (w : Word) :
    R (tri e e (tri e e (tri c a (tri a a w))))
      (tri e e (tri e e (tri a a (tri a c w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_c tie_N23_b tie_N23_a tie_N23_f tie_N23_e tie_F_fbbb tie_F_daaa
    tie_F_eaaa tie_F_deee w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_baaa tie_F_faaa tie_F_cbbb tie_F_ceee in
/-- `w.c.aaa.e^4 ~ w.aaa.c.e^4` -/
theorem bond4B_caaa_e (w : Word) :
    R (tri (tri (tri (tri w c a) a a) e e) e e)
      (tri (tri (tri (tri w a a) a c) e e) e e) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_e tie_N23_c tie_N23_b tie_N23_a tie_N23_f tie_N23_e
    tie_F_cbbb tie_F_baaa tie_F_faaa tie_F_ceee w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_F_daaa
  tie_F_eaaa tie_F_fbbb tie_F_deee tie_pbB_e in
/-- `eee.c.aaa ~ eee.aaa.c` -/
theorem bond7_caaa_e :
    R (tri e e (tri e c (tri a a a)))
      (tri e e (tri e a (tri a a c))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_e tie_N23_c tie_N23_b tie_N23_a tie_N23_e tie_F_fbbb
    tie_F_daaa tie_F_eaaa tie_F_deee tie_pbB_e)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_daaa tie_F_eaaa tie_F_fbbb
  tie_F_deee tie_pbF_e in
/-- `c.aaa.w ~ aaa.c.w` -/
theorem bondF_caaa_e (w : Word) :
    R (tri c a (tri a a w))
      (tri a a (tri a c w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_c tie_N23_b tie_N23_a tie_N23_f tie_N23_e tie_F_fbbb tie_F_daaa tie_F_eaaa
    tie_F_deee tie_pbF_e w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_baaa tie_F_faaa tie_F_cbbb tie_F_ceee tie_pbB_e in
/-- `w.c.aaa ~ w.aaa.c` -/
theorem bondB_caaa_e (w : Word) :
    R (tri (tri w c a) a a)
      (tri (tri w a a) a c) :=
  (behind tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_e tie_N23_c tie_N23_b tie_N23_a tie_N23_f tie_N23_e
    tie_F_cbbb tie_F_baaa tie_F_faaa tie_F_ceee tie_pbB_e w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_baaa tie_F_faaa tie_F_eddd
  tie_F_bfff in
/-- `f^4.c.aaa.w ~ f^4.aaa.c.w` -/
theorem bond4F_caaa_f (w : Word) :
    R (tri f f (tri f f (tri c a (tri a a w))))
      (tri f f (tri f f (tri a a (tri a c w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_a tie_N23_e tie_N23_f tie_F_eddd tie_F_baaa
    tie_F_faaa tie_F_bfff w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_daaa tie_F_eaaa tie_F_cddd tie_F_cfff in
/-- `w.c.aaa.f^4 ~ w.aaa.c.f^4` -/
theorem bond4B_caaa_f (w : Word) :
    R (tri (tri (tri (tri w c a) a a) f f) f f)
      (tri (tri (tri (tri w a a) a c) f f) f f) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_f tie_N23_c tie_N23_d tie_N23_a tie_N23_e tie_N23_f
    tie_F_cddd tie_F_daaa tie_F_eaaa tie_F_cfff w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_f tie_F_baaa
  tie_F_faaa tie_F_eddd tie_F_bfff tie_pbB_f in
/-- `fff.c.aaa ~ fff.aaa.c` -/
theorem bond7_caaa_f :
    R (tri f f (tri f c (tri a a a)))
      (tri f f (tri f a (tri a a c))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_f tie_N23_c tie_N23_d tie_N23_a tie_N23_f tie_F_eddd
    tie_F_baaa tie_F_faaa tie_F_bfff tie_pbB_f)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_baaa tie_F_faaa tie_F_eddd
  tie_F_bfff tie_pbF_f in
/-- `c.aaa.w ~ aaa.c.w` -/
theorem bondF_caaa_f (w : Word) :
    R (tri c a (tri a a w))
      (tri a a (tri a c w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_a tie_N23_e tie_N23_f tie_F_eddd tie_F_baaa tie_F_faaa
    tie_F_bfff tie_pbF_f w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_daaa tie_F_eaaa tie_F_cddd tie_F_cfff tie_pbB_f in
/-- `w.c.aaa ~ w.aaa.c` -/
theorem bondB_caaa_f (w : Word) :
    R (tri (tri w c a) a a)
      (tri (tri w a a) a c) :=
  (behind tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_f tie_N23_c tie_N23_d tie_N23_a tie_N23_e tie_N23_f
    tie_F_cddd tie_F_daaa tie_F_eaaa tie_F_cfff tie_pbB_f w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_faaa tie_F_abbb tie_F_fbbb
  tie_F_ceee in
/-- `a^4.d.bbb.w ~ a^4.bbb.d.w` -/
theorem bond4F_dbbb_a (w : Word) :
    R (tri a a (tri a a (tri d b (tri b b w))))
      (tri a a (tri a a (tri b b (tri b d w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_d tie_N23_e tie_N23_b tie_N23_c tie_N23_a tie_F_ceee tie_F_fbbb
    tie_F_abbb tie_F_faaa w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_daaa tie_F_cbbb tie_F_ebbb tie_F_deee in
/-- `w.d.bbb.a^4 ~ w.bbb.d.a^4` -/
theorem bond4B_dbbb_a (w : Word) :
    R (tri (tri (tri (tri w d b) b b) a a) a a)
      (tri (tri (tri (tri w b b) b d) a a) a a) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_a tie_N23_d tie_N23_e tie_N23_b tie_N23_c tie_N23_a
    tie_F_deee tie_F_ebbb tie_F_cbbb tie_F_daaa w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_F_faaa
  tie_F_abbb tie_F_fbbb tie_F_ceee tie_pbB_a in
/-- `aaa.d.bbb ~ aaa.bbb.d` -/
theorem bond7_dbbb_a :
    R (tri a a (tri a d (tri b b b)))
      (tri a a (tri a b (tri b b d))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_a tie_N23_d tie_N23_e tie_N23_b tie_N23_a tie_F_ceee
    tie_F_fbbb tie_F_abbb tie_F_faaa tie_pbB_a)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_faaa tie_F_abbb tie_F_fbbb
  tie_F_ceee tie_pbF_a in
/-- `d.bbb.w ~ bbb.d.w` -/
theorem bondF_dbbb_a (w : Word) :
    R (tri d b (tri b b w))
      (tri b b (tri b d w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_d tie_N23_e tie_N23_b tie_N23_c tie_N23_a tie_F_ceee tie_F_fbbb tie_F_abbb
    tie_F_faaa tie_pbF_a w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_daaa tie_F_cbbb tie_F_ebbb tie_F_deee tie_pbB_a in
/-- `w.d.bbb ~ w.bbb.d` -/
theorem bondB_dbbb_a (w : Word) :
    R (tri (tri w d b) b b)
      (tri (tri w b b) b d) :=
  (behind tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_a tie_N23_d tie_N23_e tie_N23_b tie_N23_c tie_N23_a
    tie_F_deee tie_F_ebbb tie_F_cbbb tie_F_daaa tie_pbB_a w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_cbbb tie_F_ebbb tie_F_eccc
  tie_F_afff in
/-- `c^4.d.bbb.w ~ c^4.bbb.d.w` -/
theorem bond4F_dbbb_c (w : Word) :
    R (tri c c (tri c c (tri d b (tri b b w))))
      (tri c c (tri c c (tri b b (tri b d w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_d tie_N23_f tie_N23_b tie_N23_a tie_N23_c tie_F_afff tie_F_ebbb
    tie_F_cbbb tie_F_eccc w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_abbb tie_F_fbbb tie_F_dccc tie_F_dfff in
/-- `w.d.bbb.c^4 ~ w.bbb.d.c^4` -/
theorem bond4B_dbbb_c (w : Word) :
    R (tri (tri (tri (tri w d b) b b) c c) c c)
      (tri (tri (tri (tri w b b) b d) c c) c c) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_c tie_N23_d tie_N23_f tie_N23_b tie_N23_a tie_N23_c
    tie_F_dfff tie_F_fbbb tie_F_abbb tie_F_dccc w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_cbbb
  tie_F_ebbb tie_F_eccc tie_F_afff tie_pbB_c in
/-- `ccc.d.bbb ~ ccc.bbb.d` -/
theorem bond7_dbbb_c :
    R (tri c c (tri c d (tri b b b)))
      (tri c c (tri c b (tri b b d))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_c tie_N23_d tie_N23_f tie_N23_b tie_N23_c tie_F_afff
    tie_F_ebbb tie_F_cbbb tie_F_eccc tie_pbB_c)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_cbbb tie_F_ebbb tie_F_eccc
  tie_F_afff tie_pbF_c in
/-- `d.bbb.w ~ bbb.d.w` -/
theorem bondF_dbbb_c (w : Word) :
    R (tri d b (tri b b w))
      (tri b b (tri b d w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_d tie_N23_f tie_N23_b tie_N23_a tie_N23_c tie_F_afff tie_F_ebbb tie_F_cbbb
    tie_F_eccc tie_pbF_c w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_abbb tie_F_fbbb tie_F_dccc tie_F_dfff tie_pbB_c in
/-- `w.d.bbb ~ w.bbb.d` -/
theorem bondB_dbbb_c (w : Word) :
    R (tri (tri w d b) b b)
      (tri (tri w b b) b d) :=
  (behind tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_c tie_N23_d tie_N23_f tie_N23_b tie_N23_a tie_N23_c
    tie_F_dfff tie_F_fbbb tie_F_abbb tie_F_dccc tie_pbB_c w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_faaa tie_F_cbbb tie_F_ebbb
  tie_F_ceee in
/-- `e^4.d.bbb.w ~ e^4.bbb.d.w` -/
theorem bond4F_dbbb_e (w : Word) :
    R (tri e e (tri e e (tri d b (tri b b w))))
      (tri e e (tri e e (tri b b (tri b d w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_d tie_N23_a tie_N23_b tie_N23_f tie_N23_e tie_F_faaa tie_F_cbbb
    tie_F_ebbb tie_F_ceee w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_daaa tie_F_abbb tie_F_fbbb tie_F_deee in
/-- `w.d.bbb.e^4 ~ w.bbb.d.e^4` -/
theorem bond4B_dbbb_e (w : Word) :
    R (tri (tri (tri (tri w d b) b b) e e) e e)
      (tri (tri (tri (tri w b b) b d) e e) e e) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_e tie_N23_d tie_N23_a tie_N23_b tie_N23_f tie_N23_e
    tie_F_daaa tie_F_abbb tie_F_fbbb tie_F_deee w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_F_faaa
  tie_F_cbbb tie_F_ebbb tie_F_ceee tie_pbB_e in
/-- `eee.d.bbb ~ eee.bbb.d` -/
theorem bond7_dbbb_e :
    R (tri e e (tri e d (tri b b b)))
      (tri e e (tri e b (tri b b d))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_e tie_N23_d tie_N23_a tie_N23_b tie_N23_e tie_F_faaa
    tie_F_cbbb tie_F_ebbb tie_F_ceee tie_pbB_e)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_faaa tie_F_cbbb tie_F_ebbb
  tie_F_ceee tie_pbF_e in
/-- `d.bbb.w ~ bbb.d.w` -/
theorem bondF_dbbb_e (w : Word) :
    R (tri d b (tri b b w))
      (tri b b (tri b d w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_d tie_N23_a tie_N23_b tie_N23_f tie_N23_e tie_F_faaa tie_F_cbbb tie_F_ebbb
    tie_F_ceee tie_pbF_e w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_daaa tie_F_abbb tie_F_fbbb tie_F_deee tie_pbB_e in
/-- `w.d.bbb ~ w.bbb.d` -/
theorem bondB_dbbb_e (w : Word) :
    R (tri (tri w d b) b b)
      (tri (tri w b b) b d) :=
  (behind tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_e tie_N23_d tie_N23_a tie_N23_b tie_N23_f tie_N23_e
    tie_F_daaa tie_F_abbb tie_F_fbbb tie_F_deee tie_pbB_e w)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_abbb tie_F_fbbb tie_F_eccc
  tie_F_afff in
/-- `f^4.d.bbb.w ~ f^4.bbb.d.w` -/
theorem bond4F_dbbb_f (w : Word) :
    R (tri f f (tri f f (tri d b (tri b b w))))
      (tri f f (tri f f (tri b b (tri b d w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_d tie_N23_c tie_N23_b tie_N23_e tie_N23_f tie_F_eccc tie_F_abbb
    tie_F_fbbb tie_F_afff w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_cbbb tie_F_ebbb tie_F_dccc tie_F_dfff in
/-- `w.d.bbb.f^4 ~ w.bbb.d.f^4` -/
theorem bond4B_dbbb_f (w : Word) :
    R (tri (tri (tri (tri w d b) b b) f f) f f)
      (tri (tri (tri (tri w b b) b d) f f) f f) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_f tie_N23_d tie_N23_c tie_N23_b tie_N23_e tie_N23_f
    tie_F_dccc tie_F_cbbb tie_F_ebbb tie_F_dfff w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_abbb
  tie_F_fbbb tie_F_eccc tie_F_afff tie_pbB_f in
/-- `fff.d.bbb ~ fff.bbb.d` -/
theorem bond7_dbbb_f :
    R (tri f f (tri f d (tri b b b)))
      (tri f f (tri f b (tri b b d))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_f tie_N23_d tie_N23_c tie_N23_b tie_N23_f tie_F_eccc
    tie_F_abbb tie_F_fbbb tie_F_afff tie_pbB_f)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_abbb tie_F_fbbb tie_F_eccc
  tie_F_afff tie_pbF_f in
/-- `d.bbb.w ~ bbb.d.w` -/
theorem bondF_dbbb_f (w : Word) :
    R (tri d b (tri b b w))
      (tri b b (tri b d w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_d tie_N23_c tie_N23_b tie_N23_e tie_N23_f tie_F_eccc tie_F_abbb tie_F_fbbb
    tie_F_afff tie_pbF_f w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_cbbb tie_F_ebbb tie_F_dccc tie_F_dfff tie_pbB_f in
/-- `w.d.bbb ~ w.bbb.d` -/
theorem bondB_dbbb_f (w : Word) :
    R (tri (tri w d b) b b)
      (tri (tri w b b) b d) :=
  (behind tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_f tie_N23_d tie_N23_c tie_N23_b tie_N23_e tie_N23_f
    tie_F_dccc tie_F_cbbb tie_F_ebbb tie_F_dfff tie_pbB_f w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_baaa tie_F_cddd tie_F_afff
  tie_F_bfff in
/-- `a^4.e.fff.w ~ a^4.fff.e.w` -/
theorem bond4F_efff_a (w : Word) :
    R (tri a a (tri a a (tri e f (tri f f w))))
      (tri a a (tri a a (tri f f (tri f e w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_e tie_N23_d tie_N23_f tie_N23_c tie_N23_a tie_F_cddd tie_F_bfff
    tie_F_afff tie_F_baaa w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_eaaa tie_F_eddd tie_F_cfff tie_F_dfff in
/-- `w.e.fff.a^4 ~ w.fff.e.a^4` -/
theorem bond4B_efff_a (w : Word) :
    R (tri (tri (tri (tri w e f) f f) a a) a a)
      (tri (tri (tri (tri w f f) f e) a a) a a) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_a tie_N23_e tie_N23_d tie_N23_f tie_N23_c tie_N23_a
    tie_F_eddd tie_F_dfff tie_F_cfff tie_F_eaaa w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_e tie_N12_f tie_N23_a tie_N23_d tie_N23_e tie_N23_f tie_F_baaa
  tie_F_cddd tie_F_afff tie_F_bfff tie_pbB_a in
/-- `aaa.e.fff ~ aaa.fff.e` -/
theorem bond7_efff_a :
    R (tri a a (tri a e (tri f f f)))
      (tri a a (tri a f (tri f f e))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_a tie_N23_e tie_N23_d tie_N23_f tie_N23_a tie_F_cddd
    tie_F_bfff tie_F_afff tie_F_baaa tie_pbB_a)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_baaa tie_F_cddd tie_F_afff
  tie_F_bfff tie_pbF_a in
/-- `e.fff.w ~ fff.e.w` -/
theorem bondF_efff_a (w : Word) :
    R (tri e f (tri f f w))
      (tri f f (tri f e w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_e tie_N23_d tie_N23_f tie_N23_c tie_N23_a tie_F_cddd tie_F_bfff tie_F_afff
    tie_F_baaa tie_pbF_a w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_eaaa tie_F_eddd tie_F_cfff tie_F_dfff tie_pbB_a in
/-- `w.e.fff ~ w.fff.e` -/
theorem bondB_efff_a (w : Word) :
    R (tri (tri w e f) f f)
      (tri (tri w f f) f e) :=
  (behind tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_a tie_N23_e tie_N23_d tie_N23_f tie_N23_c tie_N23_a
    tie_F_eddd tie_F_dfff tie_F_cfff tie_F_eaaa tie_pbB_a w)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_abbb tie_F_dccc tie_F_afff
  tie_F_bfff in
/-- `b^4.e.fff.w ~ b^4.fff.e.w` -/
theorem bond4F_efff_b (w : Word) :
    R (tri b b (tri b b (tri e f (tri f f w))))
      (tri b b (tri b b (tri f f (tri f e w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_e tie_N23_c tie_N23_f tie_N23_d tie_N23_b tie_F_dccc tie_F_afff
    tie_F_bfff tie_F_abbb w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_ebbb tie_F_eccc tie_F_cfff tie_F_dfff in
/-- `w.e.fff.b^4 ~ w.fff.e.b^4` -/
theorem bond4B_efff_b (w : Word) :
    R (tri (tri (tri (tri w e f) f f) b b) b b)
      (tri (tri (tri (tri w f f) f e) b b) b b) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_b tie_N23_e tie_N23_c tie_N23_f tie_N23_d tie_N23_b
    tie_F_eccc tie_F_cfff tie_F_dfff tie_F_ebbb w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_abbb
  tie_F_dccc tie_F_afff tie_F_bfff tie_pbB_b in
/-- `bbb.e.fff ~ bbb.fff.e` -/
theorem bond7_efff_b :
    R (tri b b (tri b e (tri f f f)))
      (tri b b (tri b f (tri f f e))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_b tie_N23_e tie_N23_c tie_N23_f tie_N23_b tie_F_dccc
    tie_F_afff tie_F_bfff tie_F_abbb tie_pbB_b)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_abbb tie_F_dccc tie_F_afff
  tie_F_bfff tie_pbF_b in
/-- `e.fff.w ~ fff.e.w` -/
theorem bondF_efff_b (w : Word) :
    R (tri e f (tri f f w))
      (tri f f (tri f e w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_e tie_N23_c tie_N23_f tie_N23_d tie_N23_b tie_F_dccc tie_F_afff tie_F_bfff
    tie_F_abbb tie_pbF_b w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_ebbb tie_F_eccc tie_F_cfff tie_F_dfff tie_pbB_b in
/-- `w.e.fff ~ w.fff.e` -/
theorem bondB_efff_b (w : Word) :
    R (tri (tri w e f) f f)
      (tri (tri w f f) f e) :=
  (behind tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_b tie_N23_e tie_N23_c tie_N23_f tie_N23_d tie_N23_b
    tie_F_eccc tie_F_cfff tie_F_dfff tie_F_ebbb tie_pbB_b w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_abbb tie_F_dccc tie_F_cfff
  tie_F_dfff in
/-- `c^4.e.fff.w ~ c^4.fff.e.w` -/
theorem bond4F_efff_c (w : Word) :
    R (tri c c (tri c c (tri e f (tri f f w))))
      (tri c c (tri c c (tri f f (tri f e w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_e tie_N23_b tie_N23_f tie_N23_a tie_N23_c tie_F_abbb tie_F_dfff
    tie_F_cfff tie_F_dccc w)

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_ebbb tie_F_eccc tie_F_afff tie_F_bfff in
/-- `w.e.fff.c^4 ~ w.fff.e.c^4` -/
theorem bond4B_efff_c (w : Word) :
    R (tri (tri (tri (tri w e f) f f) c c) c c)
      (tri (tri (tri (tri w f f) f e) c c) c c) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_c tie_N23_e tie_N23_b tie_N23_f tie_N23_a tie_N23_c
    tie_F_ebbb tie_F_bfff tie_F_afff tie_F_eccc w)

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_abbb
  tie_F_dccc tie_F_cfff tie_F_dfff tie_pbB_c in
/-- `ccc.e.fff ~ ccc.fff.e` -/
theorem bond7_efff_c :
    R (tri c c (tri c e (tri f f f)))
      (tri c c (tri c f (tri f f e))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_c tie_N23_e tie_N23_b tie_N23_f tie_N23_c tie_F_abbb
    tie_F_dfff tie_F_cfff tie_F_dccc tie_pbB_c)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_abbb tie_F_dccc tie_F_cfff
  tie_F_dfff tie_pbF_c in
/-- `e.fff.w ~ fff.e.w` -/
theorem bondF_efff_c (w : Word) :
    R (tri e f (tri f f w))
      (tri f f (tri f e w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_e tie_N23_b tie_N23_f tie_N23_a tie_N23_c tie_F_abbb tie_F_dfff tie_F_cfff
    tie_F_dccc tie_pbF_c w)

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_ebbb tie_F_eccc tie_F_afff tie_F_bfff tie_pbB_c in
/-- `w.e.fff ~ w.fff.e` -/
theorem bondB_efff_c (w : Word) :
    R (tri (tri w e f) f f)
      (tri (tri w f f) f e) :=
  (behind tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_c tie_N23_e tie_N23_b tie_N23_f tie_N23_a tie_N23_c
    tie_F_ebbb tie_F_bfff tie_F_afff tie_F_eccc tie_pbB_c w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_baaa tie_F_cddd tie_F_cfff
  tie_F_dfff in
/-- `d^4.e.fff.w ~ d^4.fff.e.w` -/
theorem bond4F_efff_d (w : Word) :
    R (tri d d (tri d d (tri e f (tri f f w))))
      (tri d d (tri d d (tri f f (tri f e w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_e tie_N23_a tie_N23_f tie_N23_b tie_N23_d tie_F_baaa tie_F_cfff
    tie_F_dfff tie_F_cddd w)

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_eaaa tie_F_eddd tie_F_afff tie_F_bfff in
/-- `w.e.fff.d^4 ~ w.fff.e.d^4` -/
theorem bond4B_efff_d (w : Word) :
    R (tri (tri (tri (tri w e f) f f) d d) d d)
      (tri (tri (tri (tri w f f) f e) d d) d d) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_d tie_N23_e tie_N23_a tie_N23_f tie_N23_b tie_N23_d
    tie_F_eaaa tie_F_afff tie_F_bfff tie_F_eddd w)

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_d tie_N23_e tie_N23_f tie_F_baaa
  tie_F_cddd tie_F_cfff tie_F_dfff tie_pbB_d in
/-- `ddd.e.fff ~ ddd.fff.e` -/
theorem bond7_efff_d :
    R (tri d d (tri d e (tri f f f)))
      (tri d d (tri d f (tri f f e))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_d tie_N23_e tie_N23_a tie_N23_f tie_N23_d tie_F_baaa
    tie_F_cfff tie_F_dfff tie_F_cddd tie_pbB_d)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_baaa tie_F_cddd tie_F_cfff
  tie_F_dfff tie_pbF_d in
/-- `e.fff.w ~ fff.e.w` -/
theorem bondF_efff_d (w : Word) :
    R (tri e f (tri f f w))
      (tri f f (tri f e w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_e tie_N23_a tie_N23_f tie_N23_b tie_N23_d tie_F_baaa tie_F_cfff tie_F_dfff
    tie_F_cddd tie_pbF_d w)

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_eaaa tie_F_eddd tie_F_afff tie_F_bfff tie_pbB_d in
/-- `w.e.fff ~ w.fff.e` -/
theorem bondB_efff_d (w : Word) :
    R (tri (tri w e f) f f)
      (tri (tri w f f) f e) :=
  (behind tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_d tie_N23_e tie_N23_a tie_N23_f tie_N23_b tie_N23_d
    tie_F_eaaa tie_F_afff tie_F_bfff tie_F_eddd tie_pbB_d w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_daaa tie_F_cbbb tie_F_aeee
  tie_F_deee in
/-- `a^4.f.eee.w ~ a^4.eee.f.w` -/
theorem bond4F_feee_a (w : Word) :
    R (tri a a (tri a a (tri f e (tri e e w))))
      (tri a a (tri a a (tri e e (tri e f w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_f tie_N23_b tie_N23_e tie_N23_c tie_N23_a tie_F_cbbb tie_F_deee
    tie_F_aeee tie_F_daaa w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_faaa tie_F_fbbb tie_F_beee tie_F_ceee in
/-- `w.f.eee.a^4 ~ w.eee.f.a^4` -/
theorem bond4B_feee_a (w : Word) :
    R (tri (tri (tri (tri w f e) e e) a a) a a)
      (tri (tri (tri (tri w e e) e f) a a) a a) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_a tie_N23_f tie_N23_b tie_N23_e tie_N23_c tie_N23_a
    tie_F_fbbb tie_F_beee tie_F_ceee tie_F_faaa w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_e tie_N23_f tie_F_daaa
  tie_F_cbbb tie_F_aeee tie_F_deee tie_pbB_a in
/-- `aaa.f.eee ~ aaa.eee.f` -/
theorem bond7_feee_a :
    R (tri a a (tri a f (tri e e e)))
      (tri a a (tri a e (tri e e f))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_a tie_N23_f tie_N23_b tie_N23_e tie_N23_a tie_F_cbbb
    tie_F_deee tie_F_aeee tie_F_daaa tie_pbB_a)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_daaa tie_F_cbbb tie_F_aeee
  tie_F_deee tie_pbF_a in
/-- `f.eee.w ~ eee.f.w` -/
theorem bondF_feee_a (w : Word) :
    R (tri f e (tri e e w))
      (tri e e (tri e f w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_f tie_N23_b tie_N23_e tie_N23_c tie_N23_a tie_F_cbbb tie_F_deee tie_F_aeee
    tie_F_daaa tie_pbF_a w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_faaa tie_F_fbbb tie_F_beee tie_F_ceee tie_pbB_a in
/-- `w.f.eee ~ w.eee.f` -/
theorem bondB_feee_a (w : Word) :
    R (tri (tri w f e) e e)
      (tri (tri w e e) e f) :=
  (behind tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_a tie_N23_f tie_N23_b tie_N23_e tie_N23_c tie_N23_a
    tie_F_fbbb tie_F_beee tie_F_ceee tie_F_faaa tie_pbB_a w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_daaa tie_F_cbbb tie_F_beee
  tie_F_ceee in
/-- `b^4.f.eee.w ~ b^4.eee.f.w` -/
theorem bond4F_feee_b (w : Word) :
    R (tri b b (tri b b (tri f e (tri e e w))))
      (tri b b (tri b b (tri e e (tri e f w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_f tie_N23_a tie_N23_e tie_N23_d tie_N23_b tie_F_daaa tie_F_ceee
    tie_F_beee tie_F_cbbb w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_faaa tie_F_fbbb tie_F_aeee tie_F_deee in
/-- `w.f.eee.b^4 ~ w.eee.f.b^4` -/
theorem bond4B_feee_b (w : Word) :
    R (tri (tri (tri (tri w f e) e e) b b) b b)
      (tri (tri (tri (tri w e e) e f) b b) b b) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_b tie_N23_f tie_N23_a tie_N23_e tie_N23_d tie_N23_b
    tie_F_faaa tie_F_aeee tie_F_deee tie_F_fbbb w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_e tie_N23_f tie_F_daaa
  tie_F_cbbb tie_F_beee tie_F_ceee tie_pbB_b in
/-- `bbb.f.eee ~ bbb.eee.f` -/
theorem bond7_feee_b :
    R (tri b b (tri b f (tri e e e)))
      (tri b b (tri b e (tri e e f))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_b tie_N23_f tie_N23_a tie_N23_e tie_N23_b tie_F_daaa
    tie_F_ceee tie_F_beee tie_F_cbbb tie_pbB_b)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_daaa tie_F_cbbb tie_F_beee
  tie_F_ceee tie_pbF_b in
/-- `f.eee.w ~ eee.f.w` -/
theorem bondF_feee_b (w : Word) :
    R (tri f e (tri e e w))
      (tri e e (tri e f w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_f tie_N23_a tie_N23_e tie_N23_d tie_N23_b tie_F_daaa tie_F_ceee tie_F_beee
    tie_F_cbbb tie_pbF_b w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_faaa tie_F_fbbb tie_F_aeee tie_F_deee tie_pbB_b in
/-- `w.f.eee ~ w.eee.f` -/
theorem bondB_feee_b (w : Word) :
    R (tri (tri w f e) e e)
      (tri (tri w e e) e f) :=
  (behind tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_b tie_N23_f tie_N23_a tie_N23_e tie_N23_d tie_N23_b
    tie_F_faaa tie_F_aeee tie_F_deee tie_F_fbbb tie_pbB_b w)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc tie_F_addd tie_F_beee
  tie_F_ceee in
/-- `c^4.f.eee.w ~ c^4.eee.f.w` -/
theorem bond4F_feee_c (w : Word) :
    R (tri c c (tri c c (tri f e (tri e e w))))
      (tri c c (tri c c (tri e e (tri e f w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_f tie_N23_d tie_N23_e tie_N23_a tie_N23_c tie_F_addd tie_F_beee
    tie_F_ceee tie_F_bccc w)

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_fccc tie_F_fddd tie_F_aeee tie_F_deee in
/-- `w.f.eee.c^4 ~ w.eee.f.c^4` -/
theorem bond4B_feee_c (w : Word) :
    R (tri (tri (tri (tri w f e) e e) c c) c c)
      (tri (tri (tri (tri w e e) e f) c c) c c) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_c tie_N23_f tie_N23_d tie_N23_e tie_N23_a tie_N23_c
    tie_F_fddd tie_F_deee tie_F_aeee tie_F_fccc w)

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_e tie_N12_f tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc
  tie_F_addd tie_F_beee tie_F_ceee tie_pbB_c in
/-- `ccc.f.eee ~ ccc.eee.f` -/
theorem bond7_feee_c :
    R (tri c c (tri c f (tri e e e)))
      (tri c c (tri c e (tri e e f))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_c tie_N23_f tie_N23_d tie_N23_e tie_N23_c tie_F_addd
    tie_F_beee tie_F_ceee tie_F_bccc tie_pbB_c)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc tie_F_addd tie_F_beee
  tie_F_ceee tie_pbF_c in
/-- `f.eee.w ~ eee.f.w` -/
theorem bondF_feee_c (w : Word) :
    R (tri f e (tri e e w))
      (tri e e (tri e f w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_f tie_N23_d tie_N23_e tie_N23_a tie_N23_c tie_F_addd tie_F_beee tie_F_ceee
    tie_F_bccc tie_pbF_c w)

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_fccc tie_F_fddd tie_F_aeee tie_F_deee tie_pbB_c in
/-- `w.f.eee ~ w.eee.f` -/
theorem bondB_feee_c (w : Word) :
    R (tri (tri w f e) e e)
      (tri (tri w e e) e f) :=
  (behind tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_c tie_N23_f tie_N23_d tie_N23_e tie_N23_a tie_N23_c
    tie_F_fddd tie_F_deee tie_F_aeee tie_F_fccc tie_pbB_c w)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc tie_F_addd tie_F_aeee
  tie_F_deee in
/-- `d^4.f.eee.w ~ d^4.eee.f.w` -/
theorem bond4F_feee_d (w : Word) :
    R (tri d d (tri d d (tri f e (tri e e w))))
      (tri d d (tri d d (tri e e (tri e f w)))) :=
  (front4 tie_refl tie_meet tie_cong tie_N23_f tie_N23_c tie_N23_e tie_N23_b tie_N23_d tie_F_bccc tie_F_aeee
    tie_F_deee tie_F_addd w)

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_fccc tie_F_fddd tie_F_beee tie_F_ceee in
/-- `w.f.eee.d^4 ~ w.eee.f.d^4` -/
theorem bond4B_feee_d (w : Word) :
    R (tri (tri (tri (tri w f e) e e) d d) d d)
      (tri (tri (tri (tri w e e) e f) d d) d d) :=
  (behind4 tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_d tie_N23_f tie_N23_c tie_N23_e tie_N23_b tie_N23_d
    tie_F_fccc tie_F_ceee tie_F_beee tie_F_fddd w)

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_e tie_N12_f tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc
  tie_F_addd tie_F_aeee tie_F_deee tie_pbB_d in
/-- `ddd.f.eee ~ ddd.eee.f` -/
theorem bond7_feee_d :
    R (tri d d (tri d f (tri e e e)))
      (tri d d (tri d e (tri e e f))) :=
  (seven tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_d tie_N23_f tie_N23_c tie_N23_e tie_N23_d tie_F_bccc
    tie_F_aeee tie_F_deee tie_F_addd tie_pbB_d)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc tie_F_addd tie_F_aeee
  tie_F_deee tie_pbF_d in
/-- `f.eee.w ~ eee.f.w` -/
theorem bondF_feee_d (w : Word) :
    R (tri f e (tri e e w))
      (tri e e (tri e f w)) :=
  (front tie_refl tie_meet tie_cong tie_N23_f tie_N23_c tie_N23_e tie_N23_b tie_N23_d tie_F_bccc tie_F_aeee tie_F_deee
    tie_F_addd tie_pbF_d w)

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_fccc tie_F_fddd tie_F_beee tie_F_ceee tie_pbB_d in
/-- `w.f.eee ~ w.eee.f` -/
theorem bondB_feee_d (w : Word) :
    R (tri (tri w f e) e e)
      (tri (tri w e e) e f) :=
  (behind tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_d tie_N23_f tie_N23_c tie_N23_e tie_N23_b tie_N23_d
    tie_F_fccc tie_F_ceee tie_F_beee tie_F_fddd tie_pbB_d w)

end

end Shell

/-! ## Both

The clauses behind every word and at seven letters, from the clause in front of every word: the pulls in front and behind along `kk`
are premises, and no other clause than those of `front`.
-/

namespace Both

section
variable {a b c d e f : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s p q : Word}, R s p → R s q → R p q)
  (tie_cong : ∀ {u u' t t' v v' : Word}, R u u' → R t t' → R v v' → R (tri u t v) (tri u' t' v'))
  (tie_N12_a : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 a) k3 k4) (tri k1 (tri k2 a k3) k4))
  (tie_N12_b : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 b) k3 k4) (tri k1 (tri k2 b k3) k4))
  (tie_N12_c : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 c) k3 k4) (tri k1 (tri k2 c k3) k4))
  (tie_N12_d : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 d) k3 k4) (tri k1 (tri k2 d k3) k4))
  (tie_N12_e : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 e) k3 k4) (tri k1 (tri k2 e k3) k4))
  (tie_N12_f : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 f) k3 k4) (tri k1 (tri k2 f k3) k4))
  (tie_N23_a : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 a k3) k4) (tri k1 k2 (tri a k3 k4)))
  (tie_N23_b : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 b k3) k4) (tri k1 k2 (tri b k3 k4)))
  (tie_N23_c : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 c k3) k4) (tri k1 k2 (tri c k3 k4)))
  (tie_N23_d : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 d k3) k4) (tri k1 k2 (tri d k3 k4)))
  (tie_N23_e : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 e k3) k4) (tri k1 k2 (tri e k3 k4)))
  (tie_N23_f : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 f k3) k4) (tri k1 k2 (tri f k3 k4)))
  (tie_F_baaa : ∀ (w : Word), R (tri b a (tri a a w)) (tri a a (tri a e w)))
  (tie_F_daaa : ∀ (w : Word), R (tri d a (tri a a w)) (tri a a (tri a f w)))
  (tie_F_eaaa : ∀ (w : Word), R (tri e a (tri a a w)) (tri a a (tri a b w)))
  (tie_F_faaa : ∀ (w : Word), R (tri f a (tri a a w)) (tri a a (tri a d w)))
  (tie_F_abbb : ∀ (w : Word), R (tri a b (tri b b w)) (tri b b (tri b e w)))
  (tie_F_cbbb : ∀ (w : Word), R (tri c b (tri b b w)) (tri b b (tri b f w)))
  (tie_F_ebbb : ∀ (w : Word), R (tri e b (tri b b w)) (tri b b (tri b a w)))
  (tie_F_fbbb : ∀ (w : Word), R (tri f b (tri b b w)) (tri b b (tri b c w)))
  (tie_F_bccc : ∀ (w : Word), R (tri b c (tri c c w)) (tri c c (tri c f w)))
  (tie_F_dccc : ∀ (w : Word), R (tri d c (tri c c w)) (tri c c (tri c e w)))
  (tie_F_eccc : ∀ (w : Word), R (tri e c (tri c c w)) (tri c c (tri c d w)))
  (tie_F_fccc : ∀ (w : Word), R (tri f c (tri c c w)) (tri c c (tri c b w)))
  (tie_F_addd : ∀ (w : Word), R (tri a d (tri d d w)) (tri d d (tri d f w)))
  (tie_F_cddd : ∀ (w : Word), R (tri c d (tri d d w)) (tri d d (tri d e w)))
  (tie_F_eddd : ∀ (w : Word), R (tri e d (tri d d w)) (tri d d (tri d c w)))
  (tie_F_fddd : ∀ (w : Word), R (tri f d (tri d d w)) (tri d d (tri d a w)))
  (tie_F_aeee : ∀ (w : Word), R (tri a e (tri e e w)) (tri e e (tri e b w)))
  (tie_F_beee : ∀ (w : Word), R (tri b e (tri e e w)) (tri e e (tri e a w)))
  (tie_F_ceee : ∀ (w : Word), R (tri c e (tri e e w)) (tri e e (tri e d w)))
  (tie_F_deee : ∀ (w : Word), R (tri d e (tri e e w)) (tri e e (tri e c w)))
  (tie_F_afff : ∀ (w : Word), R (tri a f (tri f f w)) (tri f f (tri f d w)))
  (tie_F_bfff : ∀ (w : Word), R (tri b f (tri f f w)) (tri f f (tri f c w)))
  (tie_F_cfff : ∀ (w : Word), R (tri c f (tri f f w)) (tri f f (tri f b w)))
  (tie_F_dfff : ∀ (w : Word), R (tri d f (tri f f w)) (tri f f (tri f a w)))
  (tie_pbF_a : ∀ {u v : Word}, R (tri a a u) (tri a a v) → R u v)
  (tie_pbF_b : ∀ {u v : Word}, R (tri b b u) (tri b b v) → R u v)
  (tie_pbF_c : ∀ {u v : Word}, R (tri c c u) (tri c c v) → R u v)
  (tie_pbF_d : ∀ {u v : Word}, R (tri d d u) (tri d d v) → R u v)
  (tie_pbF_e : ∀ {u v : Word}, R (tri e e u) (tri e e v) → R u v)
  (tie_pbF_f : ∀ {u v : Word}, R (tri f f u) (tri f f v) → R u v)
  (tie_pbB_a : ∀ {u v : Word}, R (tri u a a) (tri v a a) → R u v)
  (tie_pbB_b : ∀ {u v : Word}, R (tri u b b) (tri v b b) → R u v)
  (tie_pbB_c : ∀ {u v : Word}, R (tri u c c) (tri v c c) → R u v)
  (tie_pbB_d : ∀ {u v : Word}, R (tri u d d) (tri v d d) → R u v)
  (tie_pbB_e : ∀ {u v : Word}, R (tri u e e) (tri v e e) → R u v)
  (tie_pbB_f : ∀ {u v : Word}, R (tri u f f) (tri v f f) → R u v)

/-! ### At the far pair `(a, c)` and the load `f` -/

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb
  tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f in
/-- behind every word, beside four `f`: `front` at the word `f`, read inside the word -/
theorem front_behind4 (w : Word) :
    R (tri (tri (tri (tri w a c) c c) f f) f f)
      (tri (tri (tri (tri w c c) c a) f f) f f) :=
  (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_c (tri w a c) c f
    f) (tie_N12_c w a (tri c c f) f)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (Shell.front tie_refl
    tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb tie_F_dccc tie_F_fccc tie_F_dfff
    tie_pbF_f f)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_c w c (tri c a f) f)) (tie_back
    tie_refl tie_meet (tie_N12_a (tri w c c) c f f))))))

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_ebbb tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f tie_pbB_f in
/-- seven letters: `front` at the word `f`, inside the word with `ff` behind it, then the pull behind along `ff` -/
theorem front_seven :
    R (tri f f (tri f a (tri c c c)))
      (tri f f (tri f c (tri c c a))) :=
  (tie_trans tie_refl tie_meet (tie_pbB_f (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_f f f a (tri c c c)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_f f f a (tri c c c))) (tie_back tie_refl
    tie_meet (tie_N23_c (tri f f f) a c c))))) (tie_trans tie_refl tie_meet (tie_N12_c (tri f f f) (tri a c c) f f)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_c a c c f) (tie_trans tie_refl tie_meet
    (tie_N23_c a c c f) (Shell.front tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb
    tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f f)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_c (tri f f f) c (tri c a f) f)) (Nesting.at1 tie_refl tie_cong (tie_N12_f f f
    c c))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_a (tri f (tri f f c) c) c f f))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_c f (tri f f c) c a) (tie_N23_c f (tri f f c)
    c a))))))) (tie_N23_f f f c (tri c c a)))

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb
  tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f tie_pbB_f in
/-- behind every word: `front` at the word `f`, inside the word with `ff` behind it, then the pull behind along `ff`
-/
theorem front_behind (w : Word) :
    R (tri (tri w a c) c c)
      (tri (tri w c c) c a) :=
  (tie_trans tie_refl tie_meet (tie_pbB_f (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_c (tri w
    a c) c f f) (tie_N12_c w a (tri c c f) f)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Shell.front tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb
    tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f f) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_c
    c c a f)) (tie_back tie_refl tie_meet (tie_N12_c c c a f))))) (tie_back tie_refl tie_meet (tie_N12_a w (tri c c c)
    f f))))) (tie_back tie_refl tie_meet (tie_N12_c w c c a)))

/-! ### At each far pair and each load across it -/

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_ebbb
  tie_F_bccc tie_F_eccc tie_F_dfff tie_pbF_b in
/-- `w.a.ccc.b^4 ~ w.ccc.a.b^4` -/
theorem bond4B_accc_b (w : Word) :
    R (tri (tri (tri (tri w a c) c c) b b) b b)
      (tri (tri (tri (tri w c c) c a) b b) b b) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_f tie_N23_c tie_N23_d tie_N23_b
    tie_F_dfff tie_F_eccc tie_F_bccc tie_F_ebbb tie_pbF_b w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_ebbb tie_F_bccc tie_F_eccc tie_F_dfff tie_pbF_b tie_pbB_b in
/-- `bbb.a.ccc ~ bbb.ccc.a` -/
theorem bond7_accc_b :
    R (tri b b (tri b a (tri c c c)))
      (tri b b (tri b c (tri c c a))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_b tie_N23_a tie_N23_f tie_N23_c tie_N23_d
    tie_N23_b tie_F_dfff tie_F_eccc tie_F_bccc tie_F_ebbb tie_pbF_b tie_pbB_b)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_ebbb
  tie_F_bccc tie_F_eccc tie_F_dfff tie_pbF_b tie_pbB_b in
/-- `w.a.ccc ~ w.ccc.a` -/
theorem bondB_accc_b (w : Word) :
    R (tri (tri w a c) c c)
      (tri (tri w c c) c a) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_f tie_N23_c tie_N23_d tie_N23_b
    tie_F_dfff tie_F_eccc tie_F_bccc tie_F_ebbb tie_pbF_b tie_pbB_b w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_dccc
  tie_F_fccc tie_F_fddd tie_F_beee tie_pbF_d in
/-- `w.a.ccc.d^4 ~ w.ccc.a.d^4` -/
theorem bond4B_accc_d (w : Word) :
    R (tri (tri (tri (tri w a c) c c) d d) d d)
      (tri (tri (tri (tri w c c) c a) d d) d d) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_e tie_N23_c tie_N23_b tie_N23_d
    tie_F_beee tie_F_fccc tie_F_dccc tie_F_fddd tie_pbF_d w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_dccc tie_F_fccc tie_F_fddd tie_F_beee tie_pbF_d tie_pbB_d in
/-- `ddd.a.ccc ~ ddd.ccc.a` -/
theorem bond7_accc_d :
    R (tri d d (tri d a (tri c c c)))
      (tri d d (tri d c (tri c c a))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_e tie_N23_c tie_N23_b
    tie_N23_d tie_F_beee tie_F_fccc tie_F_dccc tie_F_fddd tie_pbF_d tie_pbB_d)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_dccc
  tie_F_fccc tie_F_fddd tie_F_beee tie_pbF_d tie_pbB_d in
/-- `w.a.ccc ~ w.ccc.a` -/
theorem bondB_accc_d (w : Word) :
    R (tri (tri w a c) c c)
      (tri (tri w c c) c a) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_e tie_N23_c tie_N23_b tie_N23_d
    tie_F_beee tie_F_fccc tie_F_dccc tie_F_fddd tie_pbF_d tie_pbB_d w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc
  tie_F_eccc tie_F_fddd tie_F_beee tie_pbF_e in
/-- `w.a.ccc.e^4 ~ w.ccc.a.e^4` -/
theorem bond4B_accc_e (w : Word) :
    R (tri (tri (tri (tri w a c) c c) e e) e e)
      (tri (tri (tri (tri w c c) c a) e e) e e) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_d tie_N23_c tie_N23_f tie_N23_e
    tie_F_fddd tie_F_bccc tie_F_eccc tie_F_beee tie_pbF_e w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_bccc tie_F_eccc tie_F_fddd tie_F_beee tie_pbF_e tie_pbB_e in
/-- `eee.a.ccc ~ eee.ccc.a` -/
theorem bond7_accc_e :
    R (tri e e (tri e a (tri c c c)))
      (tri e e (tri e c (tri c c a))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_d tie_N23_c tie_N23_f
    tie_N23_e tie_F_fddd tie_F_bccc tie_F_eccc tie_F_beee tie_pbF_e tie_pbB_e)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc
  tie_F_eccc tie_F_fddd tie_F_beee tie_pbF_e tie_pbB_e in
/-- `w.a.ccc ~ w.ccc.a` -/
theorem bondB_accc_e (w : Word) :
    R (tri (tri w a c) c c)
      (tri (tri w c c) c a) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_d tie_N23_c tie_N23_f tie_N23_e
    tie_F_fddd tie_F_bccc tie_F_eccc tie_F_beee tie_pbF_e tie_pbB_e w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb
  tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f in
/-- `w.a.ccc.f^4 ~ w.ccc.a.f^4` -/
theorem bond4B_accc_f (w : Word) :
    R (tri (tri (tri (tri w a c) c c) f f) f f)
      (tri (tri (tri (tri w c c) c a) f f) f f) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
    tie_F_ebbb tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_ebbb tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f tie_pbB_f in
/-- `fff.a.ccc ~ fff.ccc.a` -/
theorem bond7_accc_f :
    R (tri f f (tri f a (tri c c c)))
      (tri f f (tri f c (tri c c a))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e
    tie_N23_f tie_F_ebbb tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f tie_pbB_f)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_ebbb
  tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f tie_pbB_f in
/-- `w.a.ccc ~ w.ccc.a` -/
theorem bondB_accc_f (w : Word) :
    R (tri (tri w a c) c c)
      (tri (tri w c c) c a) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
    tie_F_ebbb tie_F_dccc tie_F_fccc tie_F_dfff tie_pbF_f tie_pbB_f w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_eaaa
  tie_F_addd tie_F_eddd tie_F_cfff tie_pbF_a in
/-- `w.b.ddd.a^4 ~ w.ddd.b.a^4` -/
theorem bond4B_bddd_a (w : Word) :
    R (tri (tri (tri (tri w b d) d d) a a) a a)
      (tri (tri (tri (tri w d d) d b) a a) a a) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_f tie_N23_d tie_N23_c tie_N23_a
    tie_F_cfff tie_F_eddd tie_F_addd tie_F_eaaa tie_pbF_a w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_eaaa tie_F_addd tie_F_eddd tie_F_cfff tie_pbF_a tie_pbB_a in
/-- `aaa.b.ddd ~ aaa.ddd.b` -/
theorem bond7_bddd_a :
    R (tri a a (tri a b (tri d d d)))
      (tri a a (tri a d (tri d d b))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_a tie_N23_b tie_N23_f tie_N23_d tie_N23_c
    tie_N23_a tie_F_cfff tie_F_eddd tie_F_addd tie_F_eaaa tie_pbF_a tie_pbB_a)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_eaaa
  tie_F_addd tie_F_eddd tie_F_cfff tie_pbF_a tie_pbB_a in
/-- `w.b.ddd ~ w.ddd.b` -/
theorem bondB_bddd_a (w : Word) :
    R (tri (tri w b d) d d)
      (tri (tri w d d) d b) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_f tie_N23_d tie_N23_c tie_N23_a
    tie_F_cfff tie_F_eddd tie_F_addd tie_F_eaaa tie_pbF_a tie_pbB_a w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_fccc
  tie_F_cddd tie_F_fddd tie_F_aeee tie_pbF_c in
/-- `w.b.ddd.c^4 ~ w.ddd.b.c^4` -/
theorem bond4B_bddd_c (w : Word) :
    R (tri (tri (tri (tri w b d) d d) c c) c c)
      (tri (tri (tri (tri w d d) d b) c c) c c) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_e tie_N23_d tie_N23_a tie_N23_c
    tie_F_aeee tie_F_fddd tie_F_cddd tie_F_fccc tie_pbF_c w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_fccc tie_F_cddd tie_F_fddd tie_F_aeee tie_pbF_c tie_pbB_c in
/-- `ccc.b.ddd ~ ccc.ddd.b` -/
theorem bond7_bddd_c :
    R (tri c c (tri c b (tri d d d)))
      (tri c c (tri c d (tri d d b))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_c tie_N23_b tie_N23_e tie_N23_d tie_N23_a
    tie_N23_c tie_F_aeee tie_F_fddd tie_F_cddd tie_F_fccc tie_pbF_c tie_pbB_c)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_fccc
  tie_F_cddd tie_F_fddd tie_F_aeee tie_pbF_c tie_pbB_c in
/-- `w.b.ddd ~ w.ddd.b` -/
theorem bondB_bddd_c (w : Word) :
    R (tri (tri w b d) d d)
      (tri (tri w d d) d b) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_e tie_N23_d tie_N23_a tie_N23_c
    tie_F_aeee tie_F_fddd tie_F_cddd tie_F_fccc tie_pbF_c tie_pbB_c w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_fccc
  tie_F_addd tie_F_eddd tie_F_aeee tie_pbF_e in
/-- `w.b.ddd.e^4 ~ w.ddd.b.e^4` -/
theorem bond4B_bddd_e (w : Word) :
    R (tri (tri (tri (tri w b d) d d) e e) e e)
      (tri (tri (tri (tri w d d) d b) e e) e e) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_N23_e
    tie_F_fccc tie_F_addd tie_F_eddd tie_F_aeee tie_pbF_e w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_fccc tie_F_addd tie_F_eddd tie_F_aeee tie_pbF_e tie_pbB_e in
/-- `eee.b.ddd ~ eee.ddd.b` -/
theorem bond7_bddd_e :
    R (tri e e (tri e b (tri d d d)))
      (tri e e (tri e d (tri d d b))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_b tie_N23_c tie_N23_d tie_N23_f
    tie_N23_e tie_F_fccc tie_F_addd tie_F_eddd tie_F_aeee tie_pbF_e tie_pbB_e)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_fccc
  tie_F_addd tie_F_eddd tie_F_aeee tie_pbF_e tie_pbB_e in
/-- `w.b.ddd ~ w.ddd.b` -/
theorem bondB_bddd_e (w : Word) :
    R (tri (tri w b d) d d)
      (tri (tri w d d) d b) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_N23_e
    tie_F_fccc tie_F_addd tie_F_eddd tie_F_aeee tie_pbF_e tie_pbB_e w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_eaaa
  tie_F_cddd tie_F_fddd tie_F_cfff tie_pbF_f in
/-- `w.b.ddd.f^4 ~ w.ddd.b.f^4` -/
theorem bond4B_bddd_f (w : Word) :
    R (tri (tri (tri (tri w b d) d d) f f) f f)
      (tri (tri (tri (tri w d d) d b) f f) f f) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_a tie_N23_d tie_N23_e tie_N23_f
    tie_F_eaaa tie_F_cddd tie_F_fddd tie_F_cfff tie_pbF_f w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_eaaa tie_F_cddd tie_F_fddd tie_F_cfff tie_pbF_f tie_pbB_f in
/-- `fff.b.ddd ~ fff.ddd.b` -/
theorem bond7_bddd_f :
    R (tri f f (tri f b (tri d d d)))
      (tri f f (tri f d (tri d d b))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_b tie_N23_a tie_N23_d tie_N23_e
    tie_N23_f tie_F_eaaa tie_F_cddd tie_F_fddd tie_F_cfff tie_pbF_f tie_pbB_f)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_eaaa
  tie_F_cddd tie_F_fddd tie_F_cfff tie_pbF_f tie_pbB_f in
/-- `w.b.ddd ~ w.ddd.b` -/
theorem bondB_bddd_f (w : Word) :
    R (tri (tri w b d) d d)
      (tri (tri w d d) d b) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_a tie_N23_d tie_N23_e tie_N23_f
    tie_F_eaaa tie_F_cddd tie_F_fddd tie_F_cfff tie_pbF_f tie_pbB_f w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_baaa
  tie_F_faaa tie_F_fbbb tie_F_deee tie_pbF_b in
/-- `w.c.aaa.b^4 ~ w.aaa.c.b^4` -/
theorem bond4B_caaa_b (w : Word) :
    R (tri (tri (tri (tri w c a) a a) b b) b b)
      (tri (tri (tri (tri w a a) a c) b b) b b) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N23_c tie_N23_e tie_N23_a tie_N23_d tie_N23_b
    tie_F_deee tie_F_faaa tie_F_baaa tie_F_fbbb tie_pbF_b w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_baaa tie_F_faaa tie_F_fbbb tie_F_deee tie_pbF_b tie_pbB_b in
/-- `bbb.c.aaa ~ bbb.aaa.c` -/
theorem bond7_caaa_b :
    R (tri b b (tri b c (tri a a a)))
      (tri b b (tri b a (tri a a c))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_b tie_N23_c tie_N23_e tie_N23_a tie_N23_d
    tie_N23_b tie_F_deee tie_F_faaa tie_F_baaa tie_F_fbbb tie_pbF_b tie_pbB_b)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_baaa
  tie_F_faaa tie_F_fbbb tie_F_deee tie_pbF_b tie_pbB_b in
/-- `w.c.aaa ~ w.aaa.c` -/
theorem bondB_caaa_b (w : Word) :
    R (tri (tri w c a) a a)
      (tri (tri w a a) a c) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N23_c tie_N23_e tie_N23_a tie_N23_d tie_N23_b
    tie_F_deee tie_F_faaa tie_F_baaa tie_F_fbbb tie_pbF_b tie_pbB_b w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_daaa
  tie_F_eaaa tie_F_eddd tie_F_bfff tie_pbF_d in
/-- `w.c.aaa.d^4 ~ w.aaa.c.d^4` -/
theorem bond4B_caaa_d (w : Word) :
    R (tri (tri (tri (tri w c a) a a) d d) d d)
      (tri (tri (tri (tri w a a) a c) d d) d d) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N23_c tie_N23_f tie_N23_a tie_N23_b tie_N23_d
    tie_F_bfff tie_F_eaaa tie_F_daaa tie_F_eddd tie_pbF_d w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_daaa tie_F_eaaa tie_F_eddd tie_F_bfff tie_pbF_d tie_pbB_d in
/-- `ddd.c.aaa ~ ddd.aaa.c` -/
theorem bond7_caaa_d :
    R (tri d d (tri d c (tri a a a)))
      (tri d d (tri d a (tri a a c))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_d tie_N23_c tie_N23_f tie_N23_a tie_N23_b
    tie_N23_d tie_F_bfff tie_F_eaaa tie_F_daaa tie_F_eddd tie_pbF_d tie_pbB_d)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_daaa
  tie_F_eaaa tie_F_eddd tie_F_bfff tie_pbF_d tie_pbB_d in
/-- `w.c.aaa ~ w.aaa.c` -/
theorem bondB_caaa_d (w : Word) :
    R (tri (tri w c a) a a)
      (tri (tri w a a) a c) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N23_c tie_N23_f tie_N23_a tie_N23_b tie_N23_d
    tie_F_bfff tie_F_eaaa tie_F_daaa tie_F_eddd tie_pbF_d tie_pbB_d w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_daaa
  tie_F_eaaa tie_F_fbbb tie_F_deee tie_pbF_e in
/-- `w.c.aaa.e^4 ~ w.aaa.c.e^4` -/
theorem bond4B_caaa_e (w : Word) :
    R (tri (tri (tri (tri w c a) a a) e e) e e)
      (tri (tri (tri (tri w a a) a c) e e) e e) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N23_c tie_N23_b tie_N23_a tie_N23_f tie_N23_e
    tie_F_fbbb tie_F_daaa tie_F_eaaa tie_F_deee tie_pbF_e w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_e tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_daaa tie_F_eaaa tie_F_fbbb tie_F_deee tie_pbF_e tie_pbB_e in
/-- `eee.c.aaa ~ eee.aaa.c` -/
theorem bond7_caaa_e :
    R (tri e e (tri e c (tri a a a)))
      (tri e e (tri e a (tri a a c))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_e tie_N23_c tie_N23_b tie_N23_a tie_N23_f
    tie_N23_e tie_F_fbbb tie_F_daaa tie_F_eaaa tie_F_deee tie_pbF_e tie_pbB_e)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_daaa
  tie_F_eaaa tie_F_fbbb tie_F_deee tie_pbF_e tie_pbB_e in
/-- `w.c.aaa ~ w.aaa.c` -/
theorem bondB_caaa_e (w : Word) :
    R (tri (tri w c a) a a)
      (tri (tri w a a) a c) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N23_c tie_N23_b tie_N23_a tie_N23_f tie_N23_e
    tie_F_fbbb tie_F_daaa tie_F_eaaa tie_F_deee tie_pbF_e tie_pbB_e w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_baaa
  tie_F_faaa tie_F_eddd tie_F_bfff tie_pbF_f in
/-- `w.c.aaa.f^4 ~ w.aaa.c.f^4` -/
theorem bond4B_caaa_f (w : Word) :
    R (tri (tri (tri (tri w c a) a a) f f) f f)
      (tri (tri (tri (tri w a a) a c) f f) f f) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N23_c tie_N23_d tie_N23_a tie_N23_e tie_N23_f
    tie_F_eddd tie_F_baaa tie_F_faaa tie_F_bfff tie_pbF_f w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_baaa tie_F_faaa tie_F_eddd tie_F_bfff tie_pbF_f tie_pbB_f in
/-- `fff.c.aaa ~ fff.aaa.c` -/
theorem bond7_caaa_f :
    R (tri f f (tri f c (tri a a a)))
      (tri f f (tri f a (tri a a c))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N12_f tie_N23_c tie_N23_d tie_N23_a tie_N23_e
    tie_N23_f tie_F_eddd tie_F_baaa tie_F_faaa tie_F_bfff tie_pbF_f tie_pbB_f)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_baaa
  tie_F_faaa tie_F_eddd tie_F_bfff tie_pbF_f tie_pbB_f in
/-- `w.c.aaa ~ w.aaa.c` -/
theorem bondB_caaa_f (w : Word) :
    R (tri (tri w c a) a a)
      (tri (tri w a a) a c) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_c tie_N12_a tie_N23_c tie_N23_d tie_N23_a tie_N23_e tie_N23_f
    tie_F_eddd tie_F_baaa tie_F_faaa tie_F_bfff tie_pbF_f tie_pbB_f w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_faaa
  tie_F_abbb tie_F_fbbb tie_F_ceee tie_pbF_a in
/-- `w.d.bbb.a^4 ~ w.bbb.d.a^4` -/
theorem bond4B_dbbb_a (w : Word) :
    R (tri (tri (tri (tri w d b) b b) a a) a a)
      (tri (tri (tri (tri w b b) b d) a a) a a) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N23_d tie_N23_e tie_N23_b tie_N23_c tie_N23_a
    tie_F_ceee tie_F_fbbb tie_F_abbb tie_F_faaa tie_pbF_a w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e
  tie_F_faaa tie_F_abbb tie_F_fbbb tie_F_ceee tie_pbF_a tie_pbB_a in
/-- `aaa.d.bbb ~ aaa.bbb.d` -/
theorem bond7_dbbb_a :
    R (tri a a (tri a d (tri b b b)))
      (tri a a (tri a b (tri b b d))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_a tie_N23_d tie_N23_e tie_N23_b tie_N23_c
    tie_N23_a tie_F_ceee tie_F_fbbb tie_F_abbb tie_F_faaa tie_pbF_a tie_pbB_a)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_faaa
  tie_F_abbb tie_F_fbbb tie_F_ceee tie_pbF_a tie_pbB_a in
/-- `w.d.bbb ~ w.bbb.d` -/
theorem bondB_dbbb_a (w : Word) :
    R (tri (tri w d b) b b)
      (tri (tri w b b) b d) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N23_d tie_N23_e tie_N23_b tie_N23_c tie_N23_a
    tie_F_ceee tie_F_fbbb tie_F_abbb tie_F_faaa tie_pbF_a tie_pbB_a w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_cbbb
  tie_F_ebbb tie_F_eccc tie_F_afff tie_pbF_c in
/-- `w.d.bbb.c^4 ~ w.bbb.d.c^4` -/
theorem bond4B_dbbb_c (w : Word) :
    R (tri (tri (tri (tri w d b) b b) c c) c c)
      (tri (tri (tri (tri w b b) b d) c c) c c) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N23_d tie_N23_f tie_N23_b tie_N23_a tie_N23_c
    tie_F_afff tie_F_ebbb tie_F_cbbb tie_F_eccc tie_pbF_c w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f
  tie_F_cbbb tie_F_ebbb tie_F_eccc tie_F_afff tie_pbF_c tie_pbB_c in
/-- `ccc.d.bbb ~ ccc.bbb.d` -/
theorem bond7_dbbb_c :
    R (tri c c (tri c d (tri b b b)))
      (tri c c (tri c b (tri b b d))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_c tie_N23_d tie_N23_f tie_N23_b tie_N23_a
    tie_N23_c tie_F_afff tie_F_ebbb tie_F_cbbb tie_F_eccc tie_pbF_c tie_pbB_c)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_cbbb
  tie_F_ebbb tie_F_eccc tie_F_afff tie_pbF_c tie_pbB_c in
/-- `w.d.bbb ~ w.bbb.d` -/
theorem bondB_dbbb_c (w : Word) :
    R (tri (tri w d b) b b)
      (tri (tri w b b) b d) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N23_d tie_N23_f tie_N23_b tie_N23_a tie_N23_c
    tie_F_afff tie_F_ebbb tie_F_cbbb tie_F_eccc tie_pbF_c tie_pbB_c w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_faaa
  tie_F_cbbb tie_F_ebbb tie_F_ceee tie_pbF_e in
/-- `w.d.bbb.e^4 ~ w.bbb.d.e^4` -/
theorem bond4B_dbbb_e (w : Word) :
    R (tri (tri (tri (tri w d b) b b) e e) e e)
      (tri (tri (tri (tri w b b) b d) e e) e e) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N23_d tie_N23_a tie_N23_b tie_N23_f tie_N23_e
    tie_F_faaa tie_F_cbbb tie_F_ebbb tie_F_ceee tie_pbF_e w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_e tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_faaa tie_F_cbbb tie_F_ebbb tie_F_ceee tie_pbF_e tie_pbB_e in
/-- `eee.d.bbb ~ eee.bbb.d` -/
theorem bond7_dbbb_e :
    R (tri e e (tri e d (tri b b b)))
      (tri e e (tri e b (tri b b d))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_e tie_N23_d tie_N23_a tie_N23_b tie_N23_f
    tie_N23_e tie_F_faaa tie_F_cbbb tie_F_ebbb tie_F_ceee tie_pbF_e tie_pbB_e)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_faaa
  tie_F_cbbb tie_F_ebbb tie_F_ceee tie_pbF_e tie_pbB_e in
/-- `w.d.bbb ~ w.bbb.d` -/
theorem bondB_dbbb_e (w : Word) :
    R (tri (tri w d b) b b)
      (tri (tri w b b) b d) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N23_d tie_N23_a tie_N23_b tie_N23_f tie_N23_e
    tie_F_faaa tie_F_cbbb tie_F_ebbb tie_F_ceee tie_pbF_e tie_pbB_e w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_abbb
  tie_F_fbbb tie_F_eccc tie_F_afff tie_pbF_f in
/-- `w.d.bbb.f^4 ~ w.bbb.d.f^4` -/
theorem bond4B_dbbb_f (w : Word) :
    R (tri (tri (tri (tri w d b) b b) f f) f f)
      (tri (tri (tri (tri w b b) b d) f f) f f) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N23_d tie_N23_c tie_N23_b tie_N23_e tie_N23_f
    tie_F_eccc tie_F_abbb tie_F_fbbb tie_F_afff tie_pbF_f w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_abbb tie_F_fbbb tie_F_eccc tie_F_afff tie_pbF_f tie_pbB_f in
/-- `fff.d.bbb ~ fff.bbb.d` -/
theorem bond7_dbbb_f :
    R (tri f f (tri f d (tri b b b)))
      (tri f f (tri f b (tri b b d))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N12_f tie_N23_d tie_N23_c tie_N23_b tie_N23_e
    tie_N23_f tie_F_eccc tie_F_abbb tie_F_fbbb tie_F_afff tie_pbF_f tie_pbB_f)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_d tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_abbb
  tie_F_fbbb tie_F_eccc tie_F_afff tie_pbF_f tie_pbB_f in
/-- `w.d.bbb ~ w.bbb.d` -/
theorem bondB_dbbb_f (w : Word) :
    R (tri (tri w d b) b b)
      (tri (tri w b b) b d) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_d tie_N12_b tie_N23_d tie_N23_c tie_N23_b tie_N23_e tie_N23_f
    tie_F_eccc tie_F_abbb tie_F_fbbb tie_F_afff tie_pbF_f tie_pbB_f w)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_baaa
  tie_F_cddd tie_F_afff tie_F_bfff tie_pbF_a in
/-- `w.e.fff.a^4 ~ w.fff.e.a^4` -/
theorem bond4B_efff_a (w : Word) :
    R (tri (tri (tri (tri w e f) f f) a a) a a)
      (tri (tri (tri (tri w f f) f e) a a) a a) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_e tie_N23_d tie_N23_f tie_N23_c tie_N23_a
    tie_F_cddd tie_F_bfff tie_F_afff tie_F_baaa tie_pbF_a w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_baaa tie_F_cddd tie_F_afff tie_F_bfff tie_pbF_a tie_pbB_a in
/-- `aaa.e.fff ~ aaa.fff.e` -/
theorem bond7_efff_a :
    R (tri a a (tri a e (tri f f f)))
      (tri a a (tri a f (tri f f e))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_a tie_N23_e tie_N23_d tie_N23_f tie_N23_c
    tie_N23_a tie_F_cddd tie_F_bfff tie_F_afff tie_F_baaa tie_pbF_a tie_pbB_a)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_baaa
  tie_F_cddd tie_F_afff tie_F_bfff tie_pbF_a tie_pbB_a in
/-- `w.e.fff ~ w.fff.e` -/
theorem bondB_efff_a (w : Word) :
    R (tri (tri w e f) f f)
      (tri (tri w f f) f e) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_e tie_N23_d tie_N23_f tie_N23_c tie_N23_a
    tie_F_cddd tie_F_bfff tie_F_afff tie_F_baaa tie_pbF_a tie_pbB_a w)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_abbb
  tie_F_dccc tie_F_afff tie_F_bfff tie_pbF_b in
/-- `w.e.fff.b^4 ~ w.fff.e.b^4` -/
theorem bond4B_efff_b (w : Word) :
    R (tri (tri (tri (tri w e f) f f) b b) b b)
      (tri (tri (tri (tri w f f) f e) b b) b b) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_e tie_N23_c tie_N23_f tie_N23_d tie_N23_b
    tie_F_dccc tie_F_afff tie_F_bfff tie_F_abbb tie_pbF_b w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_abbb tie_F_dccc tie_F_afff tie_F_bfff tie_pbF_b tie_pbB_b in
/-- `bbb.e.fff ~ bbb.fff.e` -/
theorem bond7_efff_b :
    R (tri b b (tri b e (tri f f f)))
      (tri b b (tri b f (tri f f e))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_b tie_N23_e tie_N23_c tie_N23_f tie_N23_d
    tie_N23_b tie_F_dccc tie_F_afff tie_F_bfff tie_F_abbb tie_pbF_b tie_pbB_b)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_abbb
  tie_F_dccc tie_F_afff tie_F_bfff tie_pbF_b tie_pbB_b in
/-- `w.e.fff ~ w.fff.e` -/
theorem bondB_efff_b (w : Word) :
    R (tri (tri w e f) f f)
      (tri (tri w f f) f e) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_e tie_N23_c tie_N23_f tie_N23_d tie_N23_b
    tie_F_dccc tie_F_afff tie_F_bfff tie_F_abbb tie_pbF_b tie_pbB_b w)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_abbb
  tie_F_dccc tie_F_cfff tie_F_dfff tie_pbF_c in
/-- `w.e.fff.c^4 ~ w.fff.e.c^4` -/
theorem bond4B_efff_c (w : Word) :
    R (tri (tri (tri (tri w e f) f f) c c) c c)
      (tri (tri (tri (tri w f f) f e) c c) c c) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_e tie_N23_b tie_N23_f tie_N23_a tie_N23_c
    tie_F_abbb tie_F_dfff tie_F_cfff tie_F_dccc tie_pbF_c w)

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_abbb tie_F_dccc tie_F_cfff tie_F_dfff tie_pbF_c tie_pbB_c in
/-- `ccc.e.fff ~ ccc.fff.e` -/
theorem bond7_efff_c :
    R (tri c c (tri c e (tri f f f)))
      (tri c c (tri c f (tri f f e))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_c tie_N23_e tie_N23_b tie_N23_f tie_N23_a
    tie_N23_c tie_F_abbb tie_F_dfff tie_F_cfff tie_F_dccc tie_pbF_c tie_pbB_c)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_abbb
  tie_F_dccc tie_F_cfff tie_F_dfff tie_pbF_c tie_pbB_c in
/-- `w.e.fff ~ w.fff.e` -/
theorem bondB_efff_c (w : Word) :
    R (tri (tri w e f) f f)
      (tri (tri w f f) f e) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_e tie_N23_b tie_N23_f tie_N23_a tie_N23_c
    tie_F_abbb tie_F_dfff tie_F_cfff tie_F_dccc tie_pbF_c tie_pbB_c w)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_baaa
  tie_F_cddd tie_F_cfff tie_F_dfff tie_pbF_d in
/-- `w.e.fff.d^4 ~ w.fff.e.d^4` -/
theorem bond4B_efff_d (w : Word) :
    R (tri (tri (tri (tri w e f) f f) d d) d d)
      (tri (tri (tri (tri w f f) f e) d d) d d) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_e tie_N23_a tie_N23_f tie_N23_b tie_N23_d
    tie_F_baaa tie_F_cfff tie_F_dfff tie_F_cddd tie_pbF_d w)

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_baaa tie_F_cddd tie_F_cfff tie_F_dfff tie_pbF_d tie_pbB_d in
/-- `ddd.e.fff ~ ddd.fff.e` -/
theorem bond7_efff_d :
    R (tri d d (tri d e (tri f f f)))
      (tri d d (tri d f (tri f f e))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N12_d tie_N23_e tie_N23_a tie_N23_f tie_N23_b
    tie_N23_d tie_F_baaa tie_F_cfff tie_F_dfff tie_F_cddd tie_pbF_d tie_pbB_d)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_baaa
  tie_F_cddd tie_F_cfff tie_F_dfff tie_pbF_d tie_pbB_d in
/-- `w.e.fff ~ w.fff.e` -/
theorem bondB_efff_d (w : Word) :
    R (tri (tri w e f) f f)
      (tri (tri w f f) f e) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_e tie_N23_a tie_N23_f tie_N23_b tie_N23_d
    tie_F_baaa tie_F_cfff tie_F_dfff tie_F_cddd tie_pbF_d tie_pbB_d w)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_daaa
  tie_F_cbbb tie_F_aeee tie_F_deee tie_pbF_a in
/-- `w.f.eee.a^4 ~ w.eee.f.a^4` -/
theorem bond4B_feee_a (w : Word) :
    R (tri (tri (tri (tri w f e) e e) a a) a a)
      (tri (tri (tri (tri w e e) e f) a a) a a) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N23_f tie_N23_b tie_N23_e tie_N23_c tie_N23_a
    tie_F_cbbb tie_F_deee tie_F_aeee tie_F_daaa tie_pbF_a w)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f
  tie_F_daaa tie_F_cbbb tie_F_aeee tie_F_deee tie_pbF_a tie_pbB_a in
/-- `aaa.f.eee ~ aaa.eee.f` -/
theorem bond7_feee_a :
    R (tri a a (tri a f (tri e e e)))
      (tri a a (tri a e (tri e e f))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_a tie_N23_f tie_N23_b tie_N23_e tie_N23_c
    tie_N23_a tie_F_cbbb tie_F_deee tie_F_aeee tie_F_daaa tie_pbF_a tie_pbB_a)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_daaa
  tie_F_cbbb tie_F_aeee tie_F_deee tie_pbF_a tie_pbB_a in
/-- `w.f.eee ~ w.eee.f` -/
theorem bondB_feee_a (w : Word) :
    R (tri (tri w f e) e e)
      (tri (tri w e e) e f) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N23_f tie_N23_b tie_N23_e tie_N23_c tie_N23_a
    tie_F_cbbb tie_F_deee tie_F_aeee tie_F_daaa tie_pbF_a tie_pbB_a w)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_daaa
  tie_F_cbbb tie_F_beee tie_F_ceee tie_pbF_b in
/-- `w.f.eee.b^4 ~ w.eee.f.b^4` -/
theorem bond4B_feee_b (w : Word) :
    R (tri (tri (tri (tri w f e) e e) b b) b b)
      (tri (tri (tri (tri w e e) e f) b b) b b) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N23_f tie_N23_a tie_N23_e tie_N23_d tie_N23_b
    tie_F_daaa tie_F_ceee tie_F_beee tie_F_cbbb tie_pbF_b w)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f
  tie_F_daaa tie_F_cbbb tie_F_beee tie_F_ceee tie_pbF_b tie_pbB_b in
/-- `bbb.f.eee ~ bbb.eee.f` -/
theorem bond7_feee_b :
    R (tri b b (tri b f (tri e e e)))
      (tri b b (tri b e (tri e e f))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_b tie_N23_f tie_N23_a tie_N23_e tie_N23_d
    tie_N23_b tie_F_daaa tie_F_ceee tie_F_beee tie_F_cbbb tie_pbF_b tie_pbB_b)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_daaa
  tie_F_cbbb tie_F_beee tie_F_ceee tie_pbF_b tie_pbB_b in
/-- `w.f.eee ~ w.eee.f` -/
theorem bondB_feee_b (w : Word) :
    R (tri (tri w f e) e e)
      (tri (tri w e e) e f) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N23_f tie_N23_a tie_N23_e tie_N23_d tie_N23_b
    tie_F_daaa tie_F_ceee tie_F_beee tie_F_cbbb tie_pbF_b tie_pbB_b w)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc
  tie_F_addd tie_F_beee tie_F_ceee tie_pbF_c in
/-- `w.f.eee.c^4 ~ w.eee.f.c^4` -/
theorem bond4B_feee_c (w : Word) :
    R (tri (tri (tri (tri w f e) e e) c c) c c)
      (tri (tri (tri (tri w e e) e f) c c) c c) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N23_f tie_N23_d tie_N23_e tie_N23_a tie_N23_c
    tie_F_addd tie_F_beee tie_F_ceee tie_F_bccc tie_pbF_c w)

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_bccc tie_F_addd tie_F_beee tie_F_ceee tie_pbF_c tie_pbB_c in
/-- `ccc.f.eee ~ ccc.eee.f` -/
theorem bond7_feee_c :
    R (tri c c (tri c f (tri e e e)))
      (tri c c (tri c e (tri e e f))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_c tie_N23_f tie_N23_d tie_N23_e tie_N23_a
    tie_N23_c tie_F_addd tie_F_beee tie_F_ceee tie_F_bccc tie_pbF_c tie_pbB_c)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc
  tie_F_addd tie_F_beee tie_F_ceee tie_pbF_c tie_pbB_c in
/-- `w.f.eee ~ w.eee.f` -/
theorem bondB_feee_c (w : Word) :
    R (tri (tri w f e) e e)
      (tri (tri w e e) e f) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N23_f tie_N23_d tie_N23_e tie_N23_a tie_N23_c
    tie_F_addd tie_F_beee tie_F_ceee tie_F_bccc tie_pbF_c tie_pbB_c w)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc
  tie_F_addd tie_F_aeee tie_F_deee tie_pbF_d in
/-- `w.f.eee.d^4 ~ w.eee.f.d^4` -/
theorem bond4B_feee_d (w : Word) :
    R (tri (tri (tri (tri w f e) e e) d d) d d)
      (tri (tri (tri (tri w e e) e f) d d) d d) :=
  (front_behind4 tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N23_f tie_N23_c tie_N23_e tie_N23_b tie_N23_d
    tie_F_bccc tie_F_aeee tie_F_deee tie_F_addd tie_pbF_d w)

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f
  tie_F_bccc tie_F_addd tie_F_aeee tie_F_deee tie_pbF_d tie_pbB_d in
/-- `ddd.f.eee ~ ddd.eee.f` -/
theorem bond7_feee_d :
    R (tri d d (tri d f (tri e e e)))
      (tri d d (tri d e (tri e e f))) :=
  (front_seven tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N12_d tie_N23_f tie_N23_c tie_N23_e tie_N23_b
    tie_N23_d tie_F_bccc tie_F_aeee tie_F_deee tie_F_addd tie_pbF_d tie_pbB_d)

include tie_refl tie_meet tie_cong tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_bccc
  tie_F_addd tie_F_aeee tie_F_deee tie_pbF_d tie_pbB_d in
/-- `w.f.eee ~ w.eee.f` -/
theorem bondB_feee_d (w : Word) :
    R (tri (tri w f e) e e)
      (tri (tri w e e) e f) :=
  (front_behind tie_refl tie_meet tie_cong tie_N12_f tie_N12_e tie_N23_f tie_N23_c tie_N23_e tie_N23_b tie_N23_d
    tie_F_bccc tie_F_aeee tie_F_deee tie_F_addd tie_pbF_d tie_pbB_d w)

end

end Both

end Tristar3.CubeShell
