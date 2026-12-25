module

prelude

/-!
# Thirteen of the law's own rules carry the twenty-one

The kernel's law is untouched (`ternary/Prelude3`). `E13` is a block of thirteen of the law's twenty-one rules
of `R`, each written as the law writes it, and states the other eight as its theorems, at the same frame and the
same relation: the thirteen **carry** the twenty-one (`README.md`), and the twenty-one carry the thirteen, their
own rules. So every theorem of the law is a theorem of the thirteen by one application.

The law's 3+1, as `ternary/Prelude3` sorts it:

| slot | prelude item | rules kept | rules recovered here |
|---|---|---|---|
| +1 | the form | `tie_N12_x`, `tie_N12_y`, `tie_N12_z`, `tie_N23_x`, `tie_N23_y`, `tie_N23_z` | |
| SD | self | `tie_F_zxxx`, `tie_F_xyyy`, `tie_F_xzzz` | `tie_F_yxxx`, `tie_F_zyyy`, `tie_F_yzzz` |
| D | undo | `tie_pbF_x` | `tie_pbF_y`, `tie_pbF_z` |
| D' | odnu | `tie_pbB_y` | `tie_pbB_x`, `tie_pbB_z` |

Outside the table, the relation's own rules: `tie_meet` and `tie_cong` kept, `tie_refl` recovered.

The law's exchange (each rule read backwards, `x` and `y` exchanged) sends undo at `x` to odnu at `y`, the
nestings to the nestings, and, read as relations of the letters (each clause a tie of closed words), the clauses
`z.xxx` and `x.yyy` to each other and `x.zzz` to itself; as rules, it sends a clause in front of every word to a
clause behind it, which is no rule of the twenty-one. In that reading it keeps these thirteen, and up to the
naming of the frame they are the only thirteen of the law's rules that carry the twenty-one and are kept by an
exchange (computed by `floor.py --classify`, a bounded closure). That no twelve of the law's rules carry the
twenty-one is read in models (`floor.py`): a separation, outside the kernel.

The chains between closed words are found by a bounded closure on the strings of the three letters (at most
nine), with the three clauses in front of every letter and the two pull-backs; Lean checks each one.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section


namespace Tristar3.Floor

variable {Word : Type} {tri : Word → Word → Word → Word}

/-! ## The relation's own steps

The symmetry and the transitivity of a relation that holds reflexivity and the meet. -/

section
variable {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)

include tie_refl tie_meet in
/-- the meet at reflexivity -/
theorem tie_back {a b : Word} (h : R a b) : R b a := tie_meet h (tie_refl a)

include tie_refl tie_meet in
/-- the meet at the symmetry -/
theorem tie_trans {a b c : Word} (h : R a b) (k : R b c) : R a c :=
  tie_meet (tie_back tie_refl tie_meet h) k

end

/-! ## E13

Assumed: thirteen rules of the law, each as the law writes it. The relation's own rules: the meet and the
congruence. The +1, the form: the nesting at the three letters, both halves. Self: the cube clauses
`z.xxx.w ~ xxx.y.w`, `x.yyy.w ~ yyy.z.w` and `x.zzz.w ~ zzz.y.w` in front of every word. Undo: the pull-back in
front along `xx`. Odnu: the pull-back behind along `yy`. Recovered, as the law writes them, the eight others:
reflexivity, the clauses `y.xxx`, `z.yyy`, `y.zzz`, and the pull-backs in front along `yy`, `zz` and behind
along `xx`, `zz`.
-/

namespace E13

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
  (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)

include tie_meet tie_N23_x tie_pbF_x in
/-- reflexivity: the nesting `[x [x x x] w] ~ [x x [x x w]]` met with itself, then the pull-back in front along `xx` twice -/
theorem tie_refl (w : Word) :
    R w w :=
  (tie_pbF_x (tie_pbF_x (tie_meet (tie_N23_x x x x w) (tie_N23_x x x x w))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_x tie_pbB_y in
/-- `xxxxyyy ~ xxxyyyz`: the chain `xxxxyyyyy ~ xxxyyyzyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxyyy_xxxyyyz :
    R (tri x x (tri x x (tri y y y)))
      (tri x x (tri x y (tri y y z))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x x x) x y y)
    (tie_N23_y (tri x x x) x y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri y y y))
    (tie_N23_x x x x (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x x x) x y) y y y)
    (tie_N23_y (tri (tri x x x) x y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x x x) x y (tri y y y))
    (tie_N23_y (tri x x x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri y y (tri y y y)))
    (tie_N23_x x x x (tri y y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_y y y y y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_F_xyyy y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x y (tri y z y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_z y y y y))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x x x) y y z)
    (tie_N23_y (tri x x x) y y z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x y (tri y y z))
    (tie_N23_x x x y (tri y y z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri x x x) y y) y y y)
    (tie_N23_z (tri (tri x x x) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x x x) y y (tri z y y))
    (tie_N23_y (tri x x x) y y (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x y (tri y y (tri z y y)))
    (tie_N23_x x x y (tri y y (tri z y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxyzzz ~ zxxzzzy`: the chain `xxxyzzzyy ~ zxxzzzyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxyzzz_zxxzzzy :
    R (tri x x (tri x y (tri z z z)))
      (tri z x (tri x z (tri z z y))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x x x) y z z)
    (tie_N23_z (tri x x x) y z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x y (tri z z z))
    (tie_N23_x x x y (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri x x x) y z) z y y)
    (tie_N23_z (tri (tri x x x) y z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x x x) y z (tri z y y))
    (tie_N23_z (tri x x x) y z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x y (tri z z (tri z y y)))
    (tie_N23_x x x y (tri z z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_zxxx (tri z z (tri z y y))))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x x (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z z z y y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_F_xzzz y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x z (tri z y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_y z z y y)))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z x x) z z y)
    (tie_N23_z (tri z x x) z z y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x z x z (tri z z y))
    (tie_N23_x z x z (tri z z y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri z x x) z z) z y y)
    (tie_N23_y (tri (tri z x x) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z x x) z z (tri y y y))
    (tie_N23_z (tri z x x) z z (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x z x z (tri z z (tri y y y)))
    (tie_N23_x z x z (tri z z (tri y y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxy ~ zzzxzzz`: the chain `xxxxxxyyy ~ zzzxzzzyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxxxy_zzzxzzz :
    R (tri x x (tri x x (tri x x y)))
      (tri z z (tri z x (tri z z z))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) x x y)
    (tie_N23_x (tri x x x) x x y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri x x y))
    (tie_N23_x x x x (tri x x y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x x x) x x) x y y)
    (tie_N23_y (tri (tri x x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) x x (tri y y y))
    (tie_N23_x (tri x x x) x x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri x x (tri y y y)))
    (tie_N23_x x x x (tri x x (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (t_xxxxyyy_xxxyyyz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_x tie_pbB_y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_F_xyyy z)))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri y y z) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_y y y z z))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_F_xyyy z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x y (tri y z z) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_z y y z z))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_zxxx (tri y y (tri z z z))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x z x (tri x y y) (tri z z z))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_y x x y (tri z z z)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_zxxx y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x z z (tri x x y) (tri z z z))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_x x x y (tri z z z)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (t_xxxyzzz_zxxzzzy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xzzz tie_pbF_x tie_pbB_y))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_F_xzzz y))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z z z) x z z)
    (tie_N23_z (tri z z z) x z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z z x (tri z z z))
    (tie_N23_z z z x (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri z z z) x z) z y y)
    (tie_N23_z (tri (tri z z z) x z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z z z) x z (tri z y y))
    (tie_N23_z (tri z z z) x z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z z x (tri z z (tri z y y)))
    (tie_N23_z z z x (tri z z (tri z y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_pbF_x tie_pbB_y in
/-- `xxxyyyy ~ zxxyyyz`: the chain `xxxyyyyyy ~ zxxyyyzyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxyyyy_zxxyyyz :
    R (tri x x (tri x y (tri y y y)))
      (tri z x (tri x y (tri y y z))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x x x) y y y)
    (tie_N23_y (tri x x x) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x y (tri y y y))
    (tie_N23_x x x y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x x x) y y) y y y)
    (tie_N23_y (tri (tri x x x) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x x x) y y (tri y y y))
    (tie_N23_y (tri x x x) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x y (tri y y (tri y y y)))
    (tie_N23_x x x y (tri y y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_zxxx (tri y y (tri y y y))))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_y y y y y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_F_xyyy y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x y (tri y z y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_z y y y y)))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri z x x) y y z)
    (tie_N23_y (tri z x x) y y z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x z x y (tri y y z))
    (tie_N23_x z x y (tri y y z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri z x x) y y) y y y)
    (tie_N23_z (tri (tri z x x) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri z x x) y y (tri z y y))
    (tie_N23_y (tri z x x) y y (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x z x y (tri y y (tri z y y)))
    (tie_N23_x z x y (tri y y (tri z y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xyyyyyy ~ xzzzzzz`: the chain `xxxyyyyyy ~ xxxzzzzzz`, then the pull-back in front along the doubled `x` -/
theorem t_xyyyyyy_xzzzzzz :
    R (tri x y (tri y y (tri y y y)))
      (tri x z (tri z z (tri z z z))) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_zxxx (tri y y (tri y y y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x z x (tri x y y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_y x x y (tri y y y)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_zxxx y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x z z (tri x x y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_x x x y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (t_xxxyyyy_zxxyyyz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_pbF_x tie_pbB_y))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_F_xyyy z)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y z x (tri y y z) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_y y y z z))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_F_xyyy z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y z y (tri y z z) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_z y y z z))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_xzzz (tri y y (tri z z z)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x z (tri z y y) (tri z z z))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_y z z y (tri z z z)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_xzzz y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x x (tri z z y) (tri z z z))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z z z y (tri z z z))))))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_xzzz (tri z z z))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxx ~ xyyyyyy`: the chain `xxxxxxxyy ~ xyyyyyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxxxx_xyyyyyy :
    R (tri x x (tri x x (tri x x x)))
      (tri x y (tri y y (tri y y y))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) x x x)
    (tie_N23_x (tri x x x) x x x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri x x x))
    (tie_N23_x x x x (tri x x x))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri (tri x x x) x x) x y y)
    (tie_N23_x (tri (tri x x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) x x (tri x y y))
    (tie_N23_x (tri x x x) x x (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri x x (tri x y y)))
    (tie_N23_x x x x (tri x x (tri x y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x (tri x x y)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_x x x y y))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (t_xxxxxxy_zzzxzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x z (tri z x (tri z z z)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x z z (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_z x z z y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_F_xzzz y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x z z) z z z)
    (tie_N23_z (tri x z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z x z z (tri z z z))
    (tie_N23_z x z z (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri x z z) z z) z y y)
    (tie_N23_z (tri (tri x z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x z z) z z (tri z y y))
    (tie_N23_z (tri x z z) z z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z x z z (tri z z (tri z y y)))
    (tie_N23_z x z z (tri z z (tri z y y))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xyyyyyy_xzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x y y) y y) y y y)
    (tie_N23_y (tri (tri x y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y (tri y y y))
    (tie_N23_y (tri x y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y (tri y y y)))
    (tie_N23_y x y y (tri y y (tri y y y)))))))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x y y) y y) y y y)
    (tie_N23_y (tri (tri x y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y (tri y y y))
    (tie_N23_y (tri x y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y (tri y y y)))
    (tie_N23_y x y y (tri y y (tri y y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxyxxx ~ zzzzzzz`: the chain `xxxyxxxyy ~ zzzzzzzyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxyxxx_zzzzzzz :
    R (tri x x (tri x y (tri x x x)))
      (tri z z (tri z z (tri z z z))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) y x x)
    (tie_N23_x (tri x x x) y x x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x y (tri x x x))
    (tie_N23_x x x y (tri x x x))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri (tri x x x) y x) x y y)
    (tie_N23_x (tri (tri x x x) y x) x y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) y x (tri x y y))
    (tie_N23_x (tri x x x) y x (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x y (tri x x (tri x y y)))
    (tie_N23_x x x y (tri x x (tri x y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_zxxx (tri x x (tri x y y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x z x (tri x x (tri x x y)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_x x x y y))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (t_xxxxxxy_zzzxzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z x (tri z z z)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x z z (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_z x z z y)))))))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_F_xzzz y)))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z z z) z z z)
    (tie_N23_z (tri z z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z z z (tri z z z))
    (tie_N23_z z z z (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri z z z) z z) z y y)
    (tie_N23_z (tri (tri z z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z z z) z z (tri z y y))
    (tie_N23_z (tri z z z) z z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z z z (tri z z (tri z y y)))
    (tie_N23_z z z z (tri z z (tri z y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxz ~ xxxyxxx`: the chain `xxxxxxxxz ~ xxxxxyxxx`, then the pull-back in front along the doubled `x` -/
theorem t_xxxxxxz_xxxyxxx :
    R (tri x x (tri x x (tri x x z)))
      (tri x x (tri x y (tri x x x))) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x (tri x x x)) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x x) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_x x x x z))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (t_xxxxxxx_xyyyyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri y y (tri y y y)) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y y y (tri y y y) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_y y y y z)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri y y (tri y y y)) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y y y (tri y y y) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_y y y y z))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (t_xyyyyyy_xzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x x (tri z z (tri z z z)) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z z z) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_z z z z z)))))))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxyxxx_zzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxz ~ xyxxx`: the chain `xxxxxxz ~ xxxyxxx`, then the pull-back in front along the doubled `x` -/
theorem t_xxxxz_xyxxx :
    R (tri x x (tri x x z))
      (tri x y (tri x x x)) :=
  (tie_pbF_x (t_xxxxxxz_xxxyxxx (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `x.yxxx ~ x.xxxz` -/
theorem k_F_yxxx :
    R (tri x y (tri x x x))
      (tri x x (tri x x z)) :=
  (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxxz_xyxxx (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the clause `yxxx.w ~ xxxz.w` in front of every word: its closed tie behind `x`, then the pull-back in front along `xx` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_x y x x w))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (k_F_yxxx (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x z) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_x x x z w))))))

include tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `zyzxzzz ~ zyzzzzy`: the chain `zyzxzzzyy ~ zyzzzzyyy`, then the pull-back behind along the doubled `y` -/
theorem t_zyzxzzz_zyzzzzy :
    R (tri z y (tri z x (tri z z z)))
      (tri z y (tri z z (tri z z y))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z y z) x z z)
    (tie_N23_z (tri z y z) x z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z y x (tri z z z))
    (tie_N23_z z y x (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri z y z) x z) z y y)
    (tie_N23_z (tri (tri z y z) x z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z y z) x z (tri z y y))
    (tie_N23_z (tri z y z) x z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z y x (tri z z (tri z y y)))
    (tie_N23_z z y x (tri z z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z x (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z z z y y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_F_xzzz y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_y z z y y))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z y z) z z y)
    (tie_N23_z (tri z y z) z z y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z y z (tri z z y))
    (tie_N23_z z y z (tri z z y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri z y z) z z) z y y)
    (tie_N23_y (tri (tri z y z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z y z) z z (tri y y y))
    (tie_N23_z (tri z y z) z z (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z y z (tri z z (tri y y y)))
    (tie_N23_z z y z (tri z z (tri y y y)))))))))))

include tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `zyyxzzz ~ zyyzzzy`: the chain `zyyxzzzyy ~ zyyzzzyyy`, then the pull-back behind along the doubled `y` -/
theorem t_zyyxzzz_zyyzzzy :
    R (tri z y (tri y x (tri z z z)))
      (tri z y (tri y z (tri z z y))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z y y) x z z)
    (tie_N23_z (tri z y y) x z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y z y x (tri z z z))
    (tie_N23_y z y x (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri z y y) x z) z y y)
    (tie_N23_z (tri (tri z y y) x z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z y y) x z (tri z y y))
    (tie_N23_z (tri z y y) x z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y z y x (tri z z (tri z y y)))
    (tie_N23_y z y x (tri z z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z y x (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z z z y y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_F_xzzz y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z y z (tri z y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_y z z y y))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z y y) z z y)
    (tie_N23_z (tri z y y) z z y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y z y z (tri z z y))
    (tie_N23_y z y z (tri z z y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri z y y) z z) z y y)
    (tie_N23_y (tri (tri z y y) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z y y) z z (tri y y y))
    (tie_N23_z (tri z y y) z z (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y z y z (tri z z (tri y y y)))
    (tie_N23_y z y z (tri z z (tri y y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxy ~ yyyyyyy`: the chain `xxxxxxxxy ~ xxyyyyyyy`, then the pull-back in front along the doubled `x` -/
theorem t_xxxxxxy_yyyyyyy :
    R (tri x x (tri x x (tri x x y)))
      (tri y y (tri y y (tri y y y))) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (t_xxxxxxy_zzzxzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x x (tri z z x) (tri z z z))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z z z x (tri z z z)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_F_xzzz x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x z (tri z y x) (tri z z z))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_y z z x (tri z z z))))))
    (tie_F_xzzz (tri y x (tri z z z)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (t_zyyxzzz_zyyzzzy (R := R) tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_x tie_pbB_y))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_xzzz (tri y z (tri z z y)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x z (tri z y z) (tri z z y))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_y z z z (tri z z y)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_xzzz z)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) (tri z z y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x x (tri z z z) (tri z z y))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z z z z (tri z z y))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x x (tri z z (tri z z z)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_z z z z y))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xyyyyyy_xzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri y y (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_y y y y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xyyyxyy ~ xzyyyyy`: the chain `xyyyxyyyy ~ xzyyyyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xyyyxyy_xzyyyyy :
    R (tri x y (tri y y (tri x y y)))
      (tri x z (tri y y (tri y y y))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x y y) y y y)
    (tie_N23_x (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri x y y))
    (tie_N23_y x y y (tri x y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x y y) y x) y y y)
    (tie_N23_y (tri (tri x y y) y x) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x y y) y y (tri y y y))
    (tie_N23_x (tri x y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri x y (tri y y y)))
    (tie_N23_y x y y (tri x y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_F_xyyy y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x y y) y y) y z y)
    (tie_N23_y (tri (tri x y y) y y) y z y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y (tri y z y))
    (tie_N23_y (tri x y y) y y (tri y z y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y (tri y z y)))
    (tie_N23_y x y y (tri y y (tri y z y))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (t_xyyyyyy_xzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x z z) z z z)
    (tie_N23_z (tri x z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z x z z (tri z z z))
    (tie_N23_z x z z (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri x z z) z z) z z y)
    (tie_N23_z (tri (tri x z z) z z) z z y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x z z) z z (tri z z y))
    (tie_N23_z (tri x z z) z z (tri z z y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z x z z (tri z z (tri z z y)))
    (tie_N23_z x z z (tri z z (tri z z y)))))))))
    (tie_F_xzzz (tri z z (tri z z y)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_zyzxzzz_zyzzzzy (R := R) tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_x tie_pbB_y)))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_xzzz (tri z x (tri z z z)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxxxxy_zzzxzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (t_xxxxxxy_yyyyyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x z y) y y y)
    (tie_N23_y (tri x z y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x z y (tri y y y))
    (tie_N23_y x z y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x z y) y y) y y y)
    (tie_N23_y (tri (tri x z y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x z y) y y (tri y y y))
    (tie_N23_y (tri x z y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x z y (tri y y (tri y y y)))
    (tie_N23_y x z y (tri y y (tri y y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xyyyx ~ xzyyy`: the chain `xyyyxyy ~ xzyyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xyyyx_xzyyy :
    R (tri x y (tri y y x))
      (tri x z (tri y y y)) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y x)
    (tie_N23_y x y y x))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x y y) y y y)
    (tie_N23_x (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri x y y))
    (tie_N23_y x y y (tri x y y)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xyyyxyy_xzyyyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x z y y)
    (tie_N23_y x z y y))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x z y) y y y)
    (tie_N23_y (tri x z y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x z y (tri y y y))
    (tie_N23_y x z y (tri y y y)))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `x.zyyy ~ x.yyyx` -/
theorem k_F_zyyy :
    R (tri x z (tri y y y))
      (tri x y (tri y y x)) :=
  (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xyyyx_xzyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the clause `zyyy.w ~ yyyx.w` in front of every word: its closed tie behind `x`, then the pull-back in front along `xx` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x x (tri y y y) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_y z y y w))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (k_F_zyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri y y x) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_y y y x w))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxzz ~ xxyxxxz`: the chain `xxxxxxxzz ~ xxxxyxxxz`, then the pull-back in front along the doubled `x` -/
theorem t_xxxxxzz_xxyxxxz :
    R (tri x x (tri x x (tri x z z)))
      (tri x x (tri y x (tri x x z))) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) x x x)
    (tie_N23_x (tri x x x) x x x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri x x x))
    (tie_N23_x x x x (tri x x x))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri (tri x x x) x x) x z z)
    (tie_N23_x (tri (tri x x x) x x) x z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) x x (tri x z z))
    (tie_N23_x (tri x x x) x x (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri x x (tri x z z)))
    (tie_N23_x x x x (tri x x (tri x z z))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (t_xxxxxxx_xyyyyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x y y) y y) y z z)
    (tie_N23_y (tri (tri x y y) y y) y z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y (tri y z z))
    (tie_N23_y (tri x y y) y y (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y (tri y z z)))
    (tie_N23_y x y y (tri y y (tri y z z)))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x y y) y y) y z z)
    (tie_N23_y (tri (tri x y y) y y) y z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y (tri y z z))
    (tie_N23_y (tri x y y) y y (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y (tri y z z)))
    (tie_N23_y x y y (tri y y (tri y z z))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (t_xyyyyyy_xzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x z z) z z z)
    (tie_N23_z (tri x z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z x z z (tri z z z))
    (tie_N23_z x z z (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri x z z) z z) z z z)
    (tie_N23_z (tri (tri x z z) z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x z z) z z (tri z z z))
    (tie_N23_z (tri x z z) z z (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z x z z (tri z z (tri z z z)))
    (tie_N23_z x z z (tri z z (tri z z z)))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x z (tri z z (tri z z z)) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z z z) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_z z z z z))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxyxxx_zzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x y (tri x x x)) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri x x x) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_x y x x z))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxzz ~ yxxxz`: the chain `xxxxxzz ~ xxyxxxz`, then the pull-back in front along the doubled `x` -/
theorem t_xxxzz_yxxxz :
    R (tri x x (tri x z z))
      (tri y x (tri x x z)) :=
  (tie_pbF_x (t_xxxxxzz_xxyxxxz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxzz ~ xxyyxxx`: the chain `xxxxxxxzz ~ xxxxyyxxx`, then the pull-back in front along the doubled `x` -/
theorem t_xxxxxzz_xxyyxxx :
    R (tri x x (tri x x (tri x z z)))
      (tri x x (tri y y (tri x x x))) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) x x x)
    (tie_N23_x (tri x x x) x x x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri x x x))
    (tie_N23_x x x x (tri x x x))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri (tri x x x) x x) x z z)
    (tie_N23_x (tri (tri x x x) x x) x z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) x x (tri x z z))
    (tie_N23_x (tri x x x) x x (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri x x (tri x z z)))
    (tie_N23_x x x x (tri x x (tri x z z))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (t_xxxxxxx_xyyyyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x y y) y y) y z z)
    (tie_N23_y (tri (tri x y y) y y) y z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y (tri y z z))
    (tie_N23_y (tri x y y) y y (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y (tri y z z)))
    (tie_N23_y x y y (tri y y (tri y z z)))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x y y) y y) y z z)
    (tie_N23_y (tri (tri x y y) y y) y z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y (tri y z z))
    (tie_N23_y (tri x y y) y y (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y (tri y z z)))
    (tie_N23_y x y y (tri y y (tri y z z))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (t_xyyyyyy_xzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x z z) z z z)
    (tie_N23_z (tri x z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z x z z (tri z z z))
    (tie_N23_z x z z (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri x z z) z z) z z z)
    (tie_N23_z (tri (tri x z z) z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x z z) z z (tri z z z))
    (tie_N23_z (tri x z z) z z (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z x z z (tri z z (tri z z z)))
    (tie_N23_z x z z (tri z z (tri z z z))))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxyxxx_zzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x z (tri x x y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_x x x y (tri x x x)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_F_zxxx y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x y y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_y x x y (tri x x x)))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxzz ~ yyxxx`: the chain `xxxxxzz ~ xxyyxxx`, then the pull-back in front along the doubled `x` -/
theorem t_xxxzz_yyxxx :
    R (tri x x (tri x z z))
      (tri y y (tri x x x)) :=
  (tie_pbF_x (t_xxxxxzz_xxyyxxx (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_x tie_pbB_y in
/-- `yyyxyyy ~ yyyyyyz`: the chain `yyyxyyyyy ~ yyyyyyzyy`, then the pull-back behind along the doubled `y` -/
theorem t_yyyxyyy_yyyyyyz :
    R (tri y y (tri y x (tri y y y)))
      (tri y y (tri y y (tri y y z))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri y y y) x y y)
    (tie_N23_y (tri y y y) x y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y x (tri y y y))
    (tie_N23_y y y x (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri y y y) x y) y y y)
    (tie_N23_y (tri (tri y y y) x y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri y y y) x y (tri y y y))
    (tie_N23_y (tri y y y) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y x (tri y y (tri y y y)))
    (tie_N23_y y y x (tri y y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y y x (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_y y y y y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_F_xyyy y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y y y (tri y z y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_z y y y y))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri y y y) y y z)
    (tie_N23_y (tri y y y) y y z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y y (tri y y z))
    (tie_N23_y y y y (tri y y z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri y y y) y y) y y y)
    (tie_N23_z (tri (tri y y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri y y y) y y (tri z y y))
    (tie_N23_y (tri y y y) y y (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y y (tri y y (tri z y y)))
    (tie_N23_y y y y (tri y y (tri z y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yyyxyyy ~ zzzzzzz`: the chain `xxyyyxyyy ~ xxzzzzzzz`, then the pull-back in front along the doubled `x` -/
theorem t_yyyxyyy_zzzzzzz :
    R (tri y y (tri y x (tri y y y)))
      (tri z z (tri z z (tri z z z))) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (t_yyyxyyy_yyyyyyz (R := R) tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_x tie_pbB_y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri y y (tri y y y)) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y y y (tri y y y) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_y y y y z))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (t_xyyyyyy_xzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x x (tri z z (tri z z z)) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z z z) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_z z z z z)))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yyyxxyy ~ zyyyxyy`: the chain `yyyxxyyyy ~ zyyyxyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_yyyxxyy_zyyyxyy :
    R (tri y y (tri y x (tri x y y)))
      (tri z y (tri y y (tri x y y))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri y y y) x y y)
    (tie_N23_x (tri y y y) x y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y x (tri x y y))
    (tie_N23_y y y x (tri x y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri y y y) x x) y y y)
    (tie_N23_y (tri (tri y y y) x x) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri y y y) x y (tri y y y))
    (tie_N23_x (tri y y y) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y x (tri x y (tri y y y)))
    (tie_N23_y y y x (tri x y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_F_xyyy y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri y y y) x y y)
    (tie_N23_y (tri y y y) x y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y x (tri y y y))
    (tie_N23_y y y x (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri y y y) x y) y z y)
    (tie_N23_y (tri (tri y y y) x y) y z y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri y y y) x y (tri y z y))
    (tie_N23_y (tri y y y) x y (tri y z y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y x (tri y y (tri y z y)))
    (tie_N23_y y y x (tri y y (tri y z y))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (t_yyyxyyy_zzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z z z) z z z)
    (tie_N23_z (tri z z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z z z (tri z z z))
    (tie_N23_z z z z (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri z z z) z z) z z y)
    (tie_N23_z (tri (tri z z z) z z) z z y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z z z) z z (tri z z y))
    (tie_N23_z (tri z z z) z z (tri z z y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z z z (tri z z (tri z z y)))
    (tie_N23_z z z z (tri z z (tri z z y)))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z z (tri z z z)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_z z z z y))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_yyyxyyy_zzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y z y (tri y x (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_y x y y y)))))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri z y y) y y y)
    (tie_N23_x (tri z y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y z y y (tri x y y))
    (tie_N23_y z y y (tri x y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri z y y) y x) y y y)
    (tie_N23_y (tri (tri z y y) y x) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri z y y) y y (tri y y y))
    (tie_N23_x (tri z y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y z y y (tri x y (tri y y y)))
    (tie_N23_y z y y (tri x y (tri y y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yyyxx ~ zyyyx`: the chain `yyyxxyy ~ zyyyxyy`, then the pull-back behind along the doubled `y` -/
theorem t_yyyxx_zyyyx :
    R (tri y y (tri y x x))
      (tri z y (tri y y x)) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y x x)
    (tie_N23_y y y x x))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri y y y) x y y)
    (tie_N23_x (tri y y y) x y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y x (tri x y y))
    (tie_N23_y y y x (tri x y y)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_yyyxxyy_zyyyxyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri z y y) y y y)
    (tie_N23_x (tri z y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y z y y (tri x y y))
    (tie_N23_y z y y (tri x y y)))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxzx ~ xxyxxxx`: the chain `xxxxxxxzx ~ xxxxyxxxx`, then the pull-back in front along the doubled `x` -/
theorem t_xxxxxzx_xxyxxxx :
    R (tri x x (tri x x (tri x z x)))
      (tri x x (tri y x (tri x x x))) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) x x x)
    (tie_N23_x (tri x x x) x x x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri x x x))
    (tie_N23_x x x x (tri x x x))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri (tri x x x) x x) x z x)
    (tie_N23_x (tri (tri x x x) x x) x z x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri x x x) x x (tri x z x))
    (tie_N23_x (tri x x x) x x (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x x (tri x x (tri x z x)))
    (tie_N23_x x x x (tri x x (tri x z x))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (t_xxxxxxx_xyyyyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x y y) y y) y z x)
    (tie_N23_y (tri (tri x y y) y y) y z x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y (tri y z x))
    (tie_N23_y (tri x y y) y y (tri y z x)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y (tri y z x)))
    (tie_N23_y x y y (tri y y (tri y z x)))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri x y y) y y) y z x)
    (tie_N23_y (tri (tri x y y) y y) y z x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri x y y) y y (tri y z x))
    (tie_N23_y (tri x y y) y y (tri y z x)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y x y y (tri y y (tri y z x)))
    (tie_N23_y x y y (tri y y (tri y z x))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (t_xyyyyyy_xzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x z z) z z z)
    (tie_N23_z (tri x z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z x z z (tri z z z))
    (tie_N23_z x z z (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri x z z) z z) z z x)
    (tie_N23_z (tri (tri x z z) z z) z z x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x z z) z z (tri z z x))
    (tie_N23_z (tri x z z) z z (tri z z x)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z x z z (tri z z (tri z z x)))
    (tie_N23_z x z z (tri z z (tri z z x)))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x z (tri z z (tri z z z)) x)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z z z) x)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_z z z z x))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxyxxx_zzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x y (tri x x x)) x)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri x x x) x)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_x y x x x))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxzx ~ yxxxx`: the chain `xxxxxzx ~ xxyxxxx`, then the pull-back in front along the doubled `x` -/
theorem t_xxxzx_yxxxx :
    R (tri x x (tri x z x))
      (tri y x (tri x x x)) :=
  (tie_pbF_x (t_xxxxxzx_xxyxxxx (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xyzzz ~ xzzzx`: the chain `xxxyzzz ~ xxxzzzx`, then the pull-back in front along the doubled `x` -/
theorem t_xyzzz_xzzzx :
    R (tri x y (tri z z z))
      (tri x z (tri z z x)) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_F_zxxx (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x z x (tri x z z) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z x x z z))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (t_xxxzz_yxxxz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x z y (tri x x z) z)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_x x x z z)))))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (t_xxxzz_yyxxx (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri z y y) y x x)
    (tie_N23_x (tri z y y) y x x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y z y y (tri x x x))
    (tie_N23_y z y y (tri x x x))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_yyyxx_zyyyx (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y x x)
    (tie_N23_y y y x x))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri y y y) x x x)
    (tie_N23_x (tri y y y) x x x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y y y x (tri x x x))
    (tie_N23_y y y x (tri x x x)))))))
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxzx_yxxxx (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x y y (tri x x z) x)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_x x x z x))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxzz_yxxxz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x y x (tri x z z) x)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z x x z x)))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x y x x z)
    (tie_N23_x y x x z))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri y x x) x z x)
    (tie_N23_z (tri y x x) x z x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x y x x (tri z z x))
    (tie_N23_x y x x (tri z z x))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxzz_yxxxz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x z z)
    (tie_N23_x x x z z))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri x x x) z z x)
    (tie_N23_z (tri x x x) z z x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x x x z (tri z z x))
    (tie_N23_x x x z (tri z z x)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `x.yzzz ~ x.zzzx` -/
theorem k_F_yzzz :
    R (tri x y (tri z z z))
      (tri x z (tri z z x)) :=
  (t_xyzzz_xzzzx (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the clause `yzzz.w ~ zzzx.w` in front of every word: its closed tie behind `x`, then the pull-back in front along `xx` -/
theorem tie_F_yzzz (w : Word) :
    R (tri y z (tri z z w)) (tri z z (tri z x w)) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri z z z) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z y z z w))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (k_F_yzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x x (tri z z x) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z z z x w))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `x.x^6 ~ x.y^6` -/
theorem k_sqF_x_y :
    R (tri x x (tri x x (tri x x x)))
      (tri x y (tri y y (tri y y y))) :=
  (t_xxxxxxx_xyyyyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the square in front of every word, `x^6.w ~ y^6.w`: `x.x^6 ~ x.y^6` behind `x`, then the pull-back in front along `xx` -/
theorem sqF_x_y (w : Word) :
    R (tri x x (tri x x (tri x x w)))
      (tri y y (tri y y (tri y y w))) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x (tri x x x)) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_x x x x w))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (k_sqF_x_y (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y x x (tri y y (tri y y y)) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y y y (tri y y y) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_y y y y w))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the pull-back in front along `yy`: `yy.u ~ yy.v` behind `y^4`, the square at `u` and at `v`, then the pull-back in front along `xx` three times -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (sqF_x_y (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y u)
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) h1))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (sqF_x_y (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y v)))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `x.x^6 ~ x.z^6` -/
theorem k_sqF_x_z :
    R (tri x x (tri x x (tri x x x)))
      (tri x z (tri z z (tri z z z))) :=
  (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxxxxx_xyyyyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)
    (t_xyyyyyy_xzzzzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the square in front of every word, `x^6.w ~ z^6.w`: `x.x^6 ~ x.z^6` behind `x`, then the pull-back in front along `xx` -/
theorem sqF_x_z (w : Word) :
    R (tri x x (tri x x (tri x x w)))
      (tri z z (tri z z (tri z z w))) :=
  (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x (tri x x x)) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_x x x x w))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (k_sqF_x_z (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z x x (tri z z (tri z z z)) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z z z) w)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_z z z z w))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the pull-back in front along `zz`: `zz.u ~ zz.v` behind `z^4`, the square at `u` and at `v`, then the pull-back in front along `xx` three times -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (sqF_x_z (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y u)
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) h1))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (sqF_x_z (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y v)))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `y^6.y ~ x^6.y` -/
theorem k_sqB_y_x :
    R (tri y y (tri y y (tri y y y)))
      (tri x x (tri x x (tri x x y))) :=
  (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxxxxy_yyyyyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the square behind every word, `w.y^6 ~ w.x^6`: `y^6.y ~ x^6.y` in front of `y`, then the pull-back behind along `yy` -/
theorem sqB_y_x (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w x x) x x) x x) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y w y y y)
    (tie_N23_y w y y y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y w y y y)
    (tie_N23_y w y y y))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y)))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri w y y) y y) y y y)
    (tie_N23_y (tri (tri w y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri w y y) y y (tri y y y))
    (tie_N23_y (tri w y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y w y y (tri y y (tri y y y)))
    (tie_N23_y w y y (tri y y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y w y (tri y y (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_y y y y y))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w) (k_sqB_y_x (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x w x (tri x x (tri x x y)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_x x x (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_x x x y y)))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x w x x x)
    (tie_N23_x w x x x)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x w x x x)
    (tie_N23_x w x x x))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri w x x) x x x)
    (tie_N23_x (tri w x x) x x x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x w x x (tri x x x))
    (tie_N23_x w x x (tri x x x)))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri w x x) x x x)
    (tie_N23_x (tri w x x) x x x))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x w x x (tri x x x))
    (tie_N23_x w x x (tri x x x))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri (tri w x x) x x) x y y)
    (tie_N23_x (tri (tri w x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x (tri w x x) x x (tri x y y))
    (tie_N23_x (tri w x x) x x (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_x w x x (tri x x (tri x y y)))
    (tie_N23_x w x x (tri x x (tri x y y))))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the pull-back behind along `xx`: `u.xx ~ v.xx` in front of `x^4`, the square at `u` and at `v`, then the pull-back behind along `yy` three times -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (sqB_y_x (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y u)
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_cong h1 ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (sqB_y_x (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y v)))))))

include tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `zzzxzzz ~ zzzzzzy`: the chain `zzzxzzzyy ~ zzzzzzyyy`, then the pull-back behind along the doubled `y` -/
theorem t_zzzxzzz_zzzzzzy :
    R (tri z z (tri z x (tri z z z)))
      (tri z z (tri z z (tri z z y))) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z z z) x z z)
    (tie_N23_z (tri z z z) x z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z z x (tri z z z))
    (tie_N23_z z z x (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri z z z) x z) z y y)
    (tie_N23_z (tri (tri z z z) x z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z z z) x z (tri z y y))
    (tie_N23_z (tri z z z) x z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z z x (tri z z (tri z y y)))
    (tie_N23_z z z x (tri z z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z x (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) x) (tie_N23_z z z y y))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_F_xzzz y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_y z z y y))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z z z) z z y)
    (tie_N23_z (tri z z z) z z y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z z z (tri z z y))
    (tie_N23_z z z z (tri z z y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri z z z) z z) z y y)
    (tie_N23_y (tri (tri z z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri z z z) z z (tri y y y))
    (tie_N23_z (tri z z z) z z (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z z z z (tri z z (tri y y y)))
    (tie_N23_z z z z (tri z z (tri y y y)))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `y^6.y ~ z^6.y` -/
theorem k_sqB_y_z :
    R (tri y y (tri y y (tri y y y)))
      (tri z z (tri z z (tri z z y))) :=
  (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxxxxy_yyyyyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (t_xxxxxxy_zzzxzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)
    (t_zzzxzzz_zzzzzzy (R := R) tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_x tie_pbB_y)))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the square behind every word, `w.y^6 ~ w.z^6`: `y^6.y ~ z^6.y` in front of `y`, then the pull-back behind along `yy` -/
theorem sqB_y_z (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w z z) z z) z z) :=
  (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y w y y y)
    (tie_N23_y w y y y)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y w y y y)
    (tie_N23_y w y y y))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y)))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri (tri w y y) y y) y y y)
    (tie_N23_y (tri (tri w y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y (tri w y y) y y (tri y y y))
    (tie_N23_y (tri w y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_y w y y (tri y y (tri y y y)))
    (tie_N23_y w y y (tri y y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y w y (tri y y (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_y y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) (tie_N23_y y y y y))))))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w) (k_sqB_y_z (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z w z (tri z z (tri z z y)) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) w) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N23_z z z (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) (tie_N23_z z z y y)))))))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z w z z z)
    (tie_N23_z w z z z)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z w z z z)
    (tie_N23_z w z z z))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri w z z) z z z)
    (tie_N23_z (tri w z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z w z z (tri z z z))
    (tie_N23_z w z z (tri z z z)))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri w z z) z z z)
    (tie_N23_z (tri w z z) z z z))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z w z z (tri z z z))
    (tie_N23_z w z z (tri z z z))))) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri (tri w z z) z z) z y y)
    (tie_N23_z (tri (tri w z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z (tri w z z) z z (tri z y y))
    (tie_N23_z (tri w z z) z z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_N12_z w z z (tri z z (tri z y y)))
    (tie_N23_z w z z (tri z z (tri z y y))))))))))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the pull-back behind along `zz`: `u.zz ~ v.zz` in front of `z^4`, the square at `u` and at `v`, then the pull-back behind along `yy` three times -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (sqB_y_z (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y u)
    (tie_trans (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (tie_cong (tie_cong h1 ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z)) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z) ((tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) z))
    (tie_back (tie_refl (R := R) tie_meet tie_N23_x tie_pbF_x) tie_meet (sqB_y_z (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y v)))))))

end

end E13

end Tristar3.Floor
