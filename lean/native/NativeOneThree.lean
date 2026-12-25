module

prelude

/-!
# The law as the congruence and one triplet, carried by the turn read both ways

The kernel's law is untouched (`ternary/Prelude3`). A frame is a side (in front, or the act read backwards) and
the three letters in an order `a b c`. The triplet at a frame: the nesting at `a`, the pull-back with the meet
along `aa`, the cube clause `c.aaa ~ aaa.b`, each read on the frame's side. One map turns the letters and changes
the side, `a b c` to `b c a`; it has order six, two steps are the turn and three the reading backwards at the same
letters. From `x y z` in front it reaches six frames, where the triplet is eighteen instances: nine roles (a part
at a letter), each read on both sides. A part read backwards is the same rule on the other side, no recursion.
Written once, with the act as a variable, the triplet is one object; a variable that is a function is
outside the kernel's form, and so is the turn as a relation of its own: here the frames are written out.

| section | rules | what |
|---|---|---|
| `Seven` | 15 | the congruence and seven roles, each read both ways: the clause and the pull-back at `x` left out |
| `Row3_x`, `Row3_z` | 12 | the congruence and the instances at frames 0, 1, 2, one pull-back in front left out |
| `Nine` | 12 | the centre (the congruence, the pull-backs in front along `xx` and behind along `yy`) and the load triplet (the nesting, the clause) in front at `x y z`, `y x z`, `z x y`: nine roles |
| `Step6` | 19 | on `R` alone, block `k` (the centre and the frames `k`, `k+1`, `k+2` of the map) gives the fourth frame's clause and the next block's centre; six steps return |
| `Instances` | 21 | the law: each instance of the triplet at the six frames |

In the rows the nesting at a letter is the law's two lines, and of the two pull-backs in front (frames 0 and 2)
the one along `zz` (`Row3_x`) or along `xx` (`Row3_z`) is left out, a theorem of the twelve.

Each of `Seven`, the rows and `Nine` carries the law: it states as theorems, as the law writes them, the law's rules
that it does not assume (twelve for `Seven` and for each row, eleven for `Nine`). The twenty-one state each of their
instances at the six frames (`Instances`). So at the map's frames they are one law. The triplet written once at
every letter the turn reads, with the turn as a relation of its own, is no section here: written out at the turn's
three letters it is the nine roles at both sides, more than `Seven` assumes.

`Step6` writes no new chain: each of its blocks is `Nine` at a naming of the letters, so on `R` alone three frames
in a row with the centre give the clause of the fourth and the centre one step on, and six steps return to
block 0. As in the rows, a frame is three words with its lines as hypotheses, no relation of its own.

Needed, in models outside the kernel (`floor.py`): each of the ten schemas over the turn fails alone; of the subgroups
of the frame symmetries (the letters permuted, the act read backwards), only the map's own and the whole group
give the law from the start, so the turn of order three fails; the congruence and each of `Seven`'s seven roles
fails alone, and so does each of a row's twelve lines and each of `Nine`'s twelve, so in `Step6` one frame does not
give the next, nor two in a row the third (the clause of frame 1, or of frame 2, fails where the other eleven
lines hold). These are statements of schemas and of written lines: the
eighteen instances are more than needed (a row writes thirteen, and one of them is a theorem).

Read so, the +1 here is the congruence, the rule the map keeps; the three are the parts it moves. That is another
reading than `ternary/Prelude3`'s table (+1 the form; self, undo, odnu) and than `NativeFloor`'s: which part would
be the self-dual one and which the two dual ones is not read, since no symmetry of the frames exchanges two parts.

The chains between closed words are found by a bounded closure on the strings of the three letters (at most
nine), with the clauses in front and behind and the pull-backs; Lean checks each one.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section


namespace Tristar3.OneThree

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

/-! ## Seven

Assumed: the congruence (+1) and seven of the triplet's nine roles, a role being a part at a letter read both
ways (a frame of the map and the frame three steps on): the nesting at the three letters (`tie_N12_*`, `tie_N23_*`), the clause
at `y` and at `z` (in front, `tie_F_xyyy` and `tie_F_yzzz`; read backwards behind every word, `tie_cB_y`,
`tie_cB_z`), and the pull-back with the meet at `y` and at `z`, in front and behind. The clause and the pull-back
at `x` are left out. Recovered, as the law writes them, the law's twelve rules that are not assumed: reflexivity,
the meet, the four other clauses in front from closed ties behind `y`, and the six pull-backs, those at `x` from
the squares `x^6 ~ y^6`. So they carry the twenty-one.
-/

namespace Seven

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
  (tie_cB_y : ∀ (w : Word), R (tri (tri w y y) y x) (tri (tri w z y) y y))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_cB_z : ∀ (w : Word), R (tri (tri w z z) z y) (tri (tri w x z) z z))
  (tie_pmF_y : ∀ {s u v : Word}, R s (tri y y u) → R s (tri y y v) → R u v)
  (tie_pmB_y : ∀ {s u v : Word}, R s (tri u y y) → R s (tri v y y) → R u v)
  (tie_pmF_z : ∀ {s u v : Word}, R s (tri z z u) → R s (tri z z v) → R u v)
  (tie_pmB_z : ∀ {s u v : Word}, R s (tri u z z) → R s (tri v z z) → R u v)

include tie_N23_y tie_pmF_y in
/-- reflexivity: the nesting `[y [y y y] w] ~ [y y [y y w]]` at `y` read twice at the pull-back with the meet along `yy` gives `[y y w] ~ [y y w]`, and that read twice gives `w ~ w` -/
theorem tie_refl (w : Word) :
    R w w :=
  (tie_pmF_y (tie_pmF_y (tie_N23_y y y y w) (tie_N23_y y y y w)) (tie_pmF_y (tie_N23_y y y y w) (tie_N23_y y y y w)))

include tie_cong tie_N23_y tie_pmF_y in
/-- the meet: both ties put behind `yy` by the congruence, then the pull-back with the meet along `yy` -/
theorem tie_meet {s a c : Word} (h1 : R s a) (h2 : R s c) :
    R a c :=
  (tie_pmF_y (tie_cong (tie_refl (R := R) tie_N23_y tie_pmF_y y) (tie_refl (R := R) tie_N23_y tie_pmF_y y) h1) (tie_cong (tie_refl (R := R) tie_N23_y tie_pmF_y y) (tie_refl (R := R) tie_N23_y tie_pmF_y y) h2))

include tie_N23_y tie_pmF_y in
/-- the pull-back in front along `yy`: the pull-back with the meet at the word `[y y u]` itself -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (tie_pmF_y (tie_refl (R := R) tie_N23_y tie_pmF_y (tri y y u)) h1)

include tie_N23_y tie_pmF_y tie_pmF_z in
/-- the pull-back in front along `zz`: the pull-back with the meet at the word `[z z u]` itself -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (tie_pmF_z (tie_refl (R := R) tie_N23_y tie_pmF_y (tri z z u)) h1)

include tie_N23_y tie_pmF_y tie_pmB_y in
/-- the pull-back behind along `yy`: the pull-back with the meet behind at `[u y y]` itself -/
theorem tie_pbB_y {u v : Word} (h1 : R (tri u y y) (tri v y y)) :
    R u v :=
  (tie_pmB_y (tie_refl (R := R) tie_N23_y tie_pmF_y (tri u y y)) h1)

include tie_N23_y tie_pmF_y tie_pmB_z in
/-- the pull-back behind along `zz`: the pull-back with the meet behind at `[u z z]` itself -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (tie_pmB_z (tie_refl (R := R) tie_N23_y tie_pmF_y (tri u z z)) h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y in
/-- `xxxzzzz ~ yyxxxzz`: the chain `yyxxxzzzz ~ yyyyxxxzz`, then the pull-back in front along the doubled `y` -/
theorem t_xxxzzzz_yyxxxzz :
    R (tri x x (tri x z (tri z z z)))
      (tri y y (tri x x (tri x z z))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z z)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y z)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y z)
    (tie_N23_z (tri x x z) z y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y z))
    (tie_N23_z x x z (tri z y z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y z)
    (tie_N23_y (tri x z z) z y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y z))
    (tie_N23_z x z z (tri y y z))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri z z z) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z x z z (tri y y z))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y z)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_F_yzzz y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y z (tri z x y) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_x z z y (tri y y z))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_F_xyyy z)))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y z z)
    (tie_N23_y (tri z z y) y z z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y z z))
    (tie_N23_y z z y (tri y z z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y z z)
    (tie_N23_x (tri z y y) y z z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x z z))
    (tie_N23_y z y y (tri x z z))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y z (tri y y y) (tri x z z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y (tri x z z))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y z (tri y y x) (tri x z z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x (tri x z z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y z y) y x (tri x z z))
    (tie_N23_y (tri y z y) y x (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y (tri y x (tri x z z)))
    (tie_N23_y y z y (tri y x (tri x z z))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri y y y) y x (tri x z z))
    (tie_N23_x (tri y y y) y x (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y (tri x x (tri x z z)))
    (tie_N23_y y y y (tri x x (tri x z z)))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_cB_z tie_pmF_y in
/-- `xxxzzzz ~ zyyyxxz`: the chain `yyxxxzzzz ~ yyzyyyxxz`, then the pull-back in front along the doubled `y` -/
theorem t_xxxzzzz_zyyyxxz :
    R (tri x x (tri x z (tri z z z)))
      (tri z y (tri y y (tri x x z))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z z)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y z)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y z)
    (tie_N23_z (tri x x z) z y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y z))
    (tie_N23_z x x z (tri z y z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y z)
    (tie_N23_y (tri x z z) z y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y z))
    (tie_N23_z x z z (tri y y z))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri z z z) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z x z z (tri y y z))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z z z (tri y y y) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y z)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y z z (tri y y x) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x z)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y x z)
    (tie_N23_y (tri z z y) y x z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y x z))
    (tie_N23_y z z y (tri y x z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x z)
    (tie_N23_x (tri z y y) y x z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x z))
    (tie_N23_y z y y (tri x x z)))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y in
/-- `yxxxzzz ~ zyyyxxz`: the chain `yxxxzzzyy ~ zyyyxxzyy`, then the pull-back behind along the doubled `y` -/
theorem t_yxxxzzz_zyyyxxz :
    R (tri y x (tri x x (tri z z z)))
      (tri z y (tri y y (tri x x z))) :=
  (tie_pbB_y (R := R) tie_N23_y tie_pmF_y tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri y x x) x z z)
    (tie_N23_z (tri y x x) x z z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x y x x (tri z z z))
    (tie_N23_x y x x (tri z z z))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri (tri y x x) x z) z y y)
    (tie_N23_z (tri (tri y x x) x z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri y x x) x z (tri z y y))
    (tie_N23_z (tri y x x) x z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x y x x (tri z z (tri z y y)))
    (tie_N23_x y x x (tri z z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y y)
    (tie_N23_z (tri x x z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y y))
    (tie_N23_z x x z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y y)
    (tie_N23_y (tri x z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y y))
    (tie_N23_z x z z (tri y y y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y x (tri z z z) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z (tri y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y x (tri z z y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri y x z) z y (tri y y y))
    (tie_N23_z (tri y x z) z y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z (tri z y (tri y y y)))
    (tie_N23_z y x z (tri z y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y z z) z y (tri y y y))
    (tie_N23_y (tri y z z) z y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z (tri y y (tri y y y)))
    (tie_N23_z y z z (tri y y (tri y y y)))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_F_yzzz (tri y y (tri y y y)))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y z x (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y y y y y))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_F_xyyy y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y z y (tri y z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z y y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z z z (tri y y y) (tri z y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y (tri z y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y z z (tri y y x) (tri z y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y x (tri z y y))
    (tie_N23_y (tri z z y) y x (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y x (tri z y y)))
    (tie_N23_y z z y (tri y x (tri z y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x (tri z y y))
    (tie_N23_x (tri z y y) y x (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x (tri z y y)))
    (tie_N23_y z y y (tri x x (tri z y y))))))))))))
    (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x z)
    (tie_N23_x (tri z y y) y x z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x z))
    (tie_N23_y z y y (tri x x z))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri (tri z y y) y x) x y y)
    (tie_N23_z (tri (tri z y y) y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x (tri z y y))
    (tie_N23_x (tri z y y) y x (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x (tri z y y)))
    (tie_N23_y z y y (tri x x (tri z y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y in
/-- `xxxzz ~ yyxxx`: the chain `yyxxxzz ~ yyyyxxx`, then the pull-back in front along the doubled `y` -/
theorem t_xxxzz_yyxxx :
    R (tri x x (tri x z z))
      (tri y y (tri x x x)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxzzzz_yyxxxzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y))
    (t_xxxzzzz_zyyyxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_cB_z tie_pmF_y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_yxxxzzz_zyyyxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y x (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y x (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri y x z) z y y)
    (tie_N23_z (tri y x z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z (tri z y y))
    (tie_N23_z y x z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y z z) z y y)
    (tie_N23_y (tri y z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z (tri y y y))
    (tie_N23_z y z z (tri y y y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y z (tri y y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y z (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x x))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y z y) y x x)
    (tie_N23_y (tri y z y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y (tri y x x))
    (tie_N23_y y z y (tri y x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri y y y) y x x)
    (tie_N23_x (tri y y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y (tri x x x))
    (tie_N23_y y y y (tri x x x)))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_cB_z tie_pmF_y in
/-- `xxxzzzz ~ yyyxxxz`: the chain `yyxxxzzzz ~ yyyyyxxxz`, then the pull-back in front along the doubled `y` -/
theorem t_xxxzzzz_yyyxxxz :
    R (tri x x (tri x z (tri z z z)))
      (tri y y (tri y x (tri x x z))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z z)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y z)
    (tie_N23_z (tri x x z) z y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y z))
    (tie_N23_z x x z (tri z y z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y z)
    (tie_N23_y (tri x z z) z y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y z))
    (tie_N23_z x z z (tri y y z)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri z z z) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z x z z (tri y y z))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y z)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z z z (tri y y y) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y z)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y z z (tri y y x) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y x z)
    (tie_N23_y (tri z z y) y x z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y x z))
    (tie_N23_y z z y (tri y x z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x z)
    (tie_N23_x (tri z y y) y x z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x z))
    (tie_N23_y z y y (tri x x z)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri y y y) (tri x x z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y z y y (tri x x z))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y y (tri y y x) (tri x x z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y y y x (tri x x z)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y in
/-- `xxxzz ~ yxxxz`: the chain `yyxxxzz ~ yyyxxxz`, then the pull-back in front along the doubled `y` -/
theorem t_xxxzz_yxxxz :
    R (tri x x (tri x z z))
      (tri y x (tri x x z)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxzzzz_yyxxxzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y))
    (t_xxxzzzz_yyyxxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_cB_z tie_pmF_y)))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y in
/-- `y.yxxx ~ y.xxxz` -/
theorem k_F_yxxx :
    R (tri y y (tri x x x))
      (tri y x (tri x x z)) :=
  (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxzz_yyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y))
    (t_xxxzz_yxxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y in
/-- the clause `yxxx.w ~ xxxz.w` in front of every word: its closed tie behind `y`, then the pull-back in front along `yy` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y y (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_x y x x w))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (k_F_yxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) w))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri x x z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_x x x z w))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y in
/-- `xxxxzzz ~ yyxxxzy`: the chain `yyxxxxzzz ~ yyyyxxxzy`, then the pull-back in front along the doubled `y` -/
theorem t_xxxxzzz_yyxxxzy :
    R (tri x x (tri x x (tri z z z)))
      (tri y y (tri x x (tri x z y))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y y)
    (tie_N23_z (tri x x z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y y))
    (tie_N23_z x x z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y y)
    (tie_N23_y (tri x z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y y))
    (tie_N23_z x z z (tri y y y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri z z z) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z x z z (tri y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_F_yzzz y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y z (tri z x y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_x z z y (tri y y y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_F_xyyy y))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y z y)
    (tie_N23_y (tri z z y) y z y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y z y))
    (tie_N23_y z z y (tri y z y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y z y)
    (tie_N23_x (tri z y y) y z y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x z y))
    (tie_N23_y z y y (tri x z y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y z (tri y y y) (tri x z y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y (tri x z y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y z (tri y y x) (tri x z y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x (tri x z y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y z y) y x (tri x z y))
    (tie_N23_y (tri y z y) y x (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y (tri y x (tri x z y)))
    (tie_N23_y y z y (tri y x (tri x z y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri y y y) y x (tri x z y))
    (tie_N23_x (tri y y y) y x (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y (tri x x (tri x z y)))
    (tie_N23_y y y y (tri x x (tri x z y))))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y in
/-- `xxxzy ~ yzxxx`: the chain `yyxxxzy ~ yyyzxxx`, then the pull-back in front along the doubled `y` -/
theorem t_xxxzy_yzxxx :
    R (tri x x (tri x z y))
      (tri y z (tri x x x)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxxzzz_yyxxxzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y y)
    (tie_N23_z (tri x x z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y y))
    (tie_N23_z x x z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y y)
    (tie_N23_y (tri x z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y y))
    (tie_N23_z x z z (tri y y y))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x z (tri y y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y x z (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x z y y)
    (tie_N23_y x z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z y) y x x)
    (tie_N23_y (tri x z y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x z y (tri y x x))
    (tie_N23_y x z y (tri y x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x y y x)
    (tie_N23_y x y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x y y) y x x)
    (tie_N23_x (tri x y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x y y (tri x x x))
    (tie_N23_y x y y (tri x x x))))))))
    (tie_F_xyyy (tri x x x))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_cB_z tie_pmF_y in
/-- `xxxxzzz ~ yyyxxxy`: the chain `yyxxxxzzz ~ yyyyyxxxy`, then the pull-back in front along the doubled `y` -/
theorem t_xxxxzzz_yyyxxxy :
    R (tri x x (tri x x (tri z z z)))
      (tri y y (tri y x (tri x x y))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y y)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y y)
    (tie_N23_z (tri x x z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y y))
    (tie_N23_z x x z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y y)
    (tie_N23_y (tri x z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y y))
    (tie_N23_z x z z (tri y y y)))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri z z z) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z x z z (tri y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y y)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z z z (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y z z (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y x y)
    (tie_N23_y (tri z z y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y x y))
    (tie_N23_y z z y (tri y x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x y)
    (tie_N23_x (tri z y y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x y))
    (tie_N23_y z y y (tri x x y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri y y y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y z y y (tri x x y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y y (tri y y x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y y y x (tri x x y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y in
/-- `xxxzy ~ yxxxy`: the chain `yyxxxzy ~ yyyxxxy`, then the pull-back in front along the doubled `y` -/
theorem t_xxxzy_yxxxy :
    R (tri x x (tri x z y))
      (tri y x (tri x x y)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxxzzz_yyxxxzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y))
    (t_xxxxzzz_yyyxxxy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_cB_z tie_pmF_y)))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y in
/-- `y.zxxx ~ y.xxxy` -/
theorem k_F_zxxx :
    R (tri y z (tri x x x))
      (tri y x (tri x x y)) :=
  (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxzy_yzxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y))
    (t_xxxzy_yxxxy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y in
/-- the clause `zxxx.w ~ xxxy.w` in front of every word: its closed tie behind `y`, then the pull-back in front along `yy` -/
theorem tie_F_zxxx (w : Word) :
    R (tri z x (tri x x w)) (tri x x (tri x y w)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_x z x x w))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (k_F_zxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) w))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri x x y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_x x x y w))))))

include tie_cong tie_N12_y tie_N23_y tie_cB_y tie_pmF_y in
/-- `y.zyyy ~ y.yyyx` -/
theorem k_F_zyyy :
    R (tri y z (tri y y y))
      (tri y y (tri y y x)) :=
  (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x))))

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_y in
/-- the clause `zyyy.w ~ yyyx.w` in front of every word: its closed tie behind `y`, then the pull-back in front along `yy` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri y y y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y z y y w))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (k_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_y tie_cB_y tie_pmF_y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) w))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y y (tri y y x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y y y x w))))))

include tie_cong tie_N12_z tie_N23_y tie_N23_z tie_cB_z tie_pmF_y in
/-- `y.xzzz ~ y.zzzy` -/
theorem k_F_xzzz :
    R (tri y x (tri z z z))
      (tri y z (tri z z y)) :=
  (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y))))

include tie_cong tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_z tie_pmF_y in
/-- the clause `xzzz.w ~ zzzy.w` in front of every word: its closed tie behind `y`, then the pull-back in front along `yy` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri z z z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z x z z w))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (k_F_xzzz (R := R) tie_cong tie_N12_z tie_N23_y tie_N23_z tie_cB_z tie_pmF_y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) w))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y w))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y in
/-- `yyxxxyx ~ yyzxxxx`: the chain `yyyyxxxyx ~ yyyyzxxxx`, then the pull-back in front along the doubled `y` -/
theorem t_yyxxxyx_yyzxxxx :
    R (tri y y (tri x x (tri x y x)))
      (tri y y (tri z x (tri x x x))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri y y y) y x (tri x y x))
    (tie_N23_x (tri y y y) y x (tri x y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y (tri x x (tri x y x)))
    (tie_N23_y y y y (tri x x (tri x y x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_cB_y y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y z y) y x (tri x y x))
    (tie_N23_y (tri y z y) y x (tri x y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y (tri y x (tri x y x)))
    (tie_N23_y y z y (tri y x (tri x y x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y z (tri y y x) (tri x y x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x (tri x y x))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cB_y z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y z (tri y y y) (tri x y x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y (tri x y x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y y x)
    (tie_N23_x (tri z y y) y y x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x y x))
    (tie_N23_y z y y (tri x y x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_cB_y z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y y x)
    (tie_N23_y (tri z z y) y y x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y y x))
    (tie_N23_y z z y (tri y y x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y z z) z y (tri y y x))
    (tie_N23_y (tri y z z) z y (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z (tri y y (tri y y x)))
    (tie_N23_z y z z (tri y y (tri y y x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_cB_z y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri y x z) z y (tri y y x))
    (tie_N23_z (tri y x z) z y (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z (tri z y (tri y y x)))
    (tie_N23_z y x z (tri z y (tri y y x)))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z z z (tri y y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y z z (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x x)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y x x)
    (tie_N23_y (tri z z y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y x x))
    (tie_N23_y z z y (tri y x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x x)
    (tie_N23_x (tri z y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x x))
    (tie_N23_y z y y (tri x x x))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y x (tri y y y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y z y y (tri x x x))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y x (tri y y x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y y y x (tri x x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y x (tri y y x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y y y x (tri x x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_F_xyyy x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y y (tri y z x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z y y x (tri x x x))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y in
/-- `xxxyx ~ zxxxx`: the chain `yyxxxyx ~ yyzxxxx`, then the pull-back in front along the doubled `y` -/
theorem t_xxxyx_zxxxx :
    R (tri x x (tri x y x))
      (tri z x (tri x x x)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (t_yyxxxyx_yyzxxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_pmF_y tie_pmB_y in
/-- `xxxxzzy ~ xyxxxzy`: the chain `xxxxzzyyy ~ xyxxxzyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxzzy_xyxxxzy :
    R (tri x x (tri x x (tri z z y)))
      (tri x y (tri x x (tri x z y))) :=
  (tie_pbB_y (R := R) tie_N23_y tie_pmF_y tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x x) x z y)
    (tie_N23_z (tri x x x) x z y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x x (tri z z y))
    (tie_N23_x x x x (tri z z y))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri (tri x x x) x z) z y y)
    (tie_N23_y (tri (tri x x x) x z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x x) x z (tri y y y))
    (tie_N23_z (tri x x x) x z (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x x (tri z z (tri y y y)))
    (tie_N23_x x x x (tri z z (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri y y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y z y y x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y x x (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y y y x x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y x x (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y y y x x))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_F_xyyy x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y x y (tri y z x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z y y x x))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_F_xyyy (tri z x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y x x (tri y y z) (tri z x x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y y y z (tri z x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_F_xyyy z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri z x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y x y (tri y z z) (tri z x x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z y y z (tri z x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_F_yzzz x))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_F_xyyy (tri z z x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y x y (tri y z z) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z y y z x))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_F_xyyy z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y x x (tri y y z) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y y y z x))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_F_xyyy x))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x y y x)
    (tie_N23_y x y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y x)
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x z y y)
    (tie_N23_y x z y y))))))))))
    (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x y x) x z y)
    (tie_N23_x (tri x y x) x z y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x y x (tri x z y))
    (tie_N23_x x y x (tri x z y))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri (tri x y x) x x) z y y)
    (tie_N23_y (tri (tri x y x) x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x y x) x z (tri y y y))
    (tie_N23_x (tri x y x) x z (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x y x (tri x z (tri y y y)))
    (tie_N23_x x y x (tri x z (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_z in
/-- `xxxxzzz ~ xyxxxzz`: the chain `xxxxzzzzz ~ xyxxxzzzz`, then the pull-back behind along the doubled `z` -/
theorem t_xxxxzzz_xyxxxzz :
    R (tri x x (tri x x (tri z z z)))
      (tri x y (tri x x (tri x z z))) :=
  (tie_pbB_z (R := R) tie_N23_y tie_pmF_y tie_pmB_z (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x x) x z z)
    (tie_N23_z (tri x x x) x z z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x x (tri z z z))
    (tie_N23_x x x x (tri z z z))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri (tri x x x) x z) z z z)
    (tie_N23_z (tri (tri x x x) x z) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x x) x z (tri z z z))
    (tie_N23_z (tri x x x) x z (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x x (tri z z (tri z z z)))
    (tie_N23_x x x x (tri z z (tri z z z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z z z)
    (tie_N23_z (tri x x z) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z z z))
    (tie_N23_z x x z (tri z z z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z z z)
    (tie_N23_y (tri x z z) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y z z))
    (tie_N23_z x z z (tri y z z)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) (tri y z z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z (tri y z z))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) (tri y z z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y (tri y z z))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y (tri y z z))
    (tie_N23_z (tri x x z) z y (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y (tri y z z)))
    (tie_N23_z x x z (tri z y (tri y z z))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y (tri y z z))
    (tie_N23_y (tri x z z) z y (tri y z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y (tri y z z)))
    (tie_N23_z x z z (tri y y (tri y z z)))))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_F_xyyy z))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x z (tri z x y) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_x z z y (tri y y z)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_F_yzzz y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x y (tri z z y) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y z))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x y (tri z z y) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y z))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_cB_z y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x y (tri z z z) (tri y y z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z x z z (tri y y z))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y z)
    (tie_N23_y (tri x z z) z y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y z))
    (tie_N23_z x z z (tri y y z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_cB_z x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y z)
    (tie_N23_z (tri x x z) z y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y z))
    (tie_N23_z x x z (tri z y z)))))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y z)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_cB_z x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) z)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z z))))))))))
    (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x y x) x z z)
    (tie_N23_x (tri x y x) x z z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x y x (tri x z z))
    (tie_N23_x x y x (tri x z z))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri (tri x y x) x x) z z z)
    (tie_N23_z (tri (tri x y x) x x) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x y x) x z (tri z z z))
    (tie_N23_x (tri x y x) x z (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x y x (tri x z (tri z z z)))
    (tie_N23_x x y x (tri x z (tri z z z)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_cB_z tie_pmF_y in
/-- `xxxxzzz ~ zyyyxxy`: the chain `yyxxxxzzz ~ yyzyyyxxy`, then the pull-back in front along the doubled `y` -/
theorem t_xxxxzzz_zyyyxxy :
    R (tri x x (tri x x (tri z z z)))
      (tri z y (tri y y (tri x x y))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y y)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y y)
    (tie_N23_z (tri x x z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y y))
    (tie_N23_z x x z (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y y)
    (tie_N23_y (tri x z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y y))
    (tie_N23_z x z z (tri y y y)))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri z z z) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z x z z (tri y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z z z (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y z z (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x y)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y x y)
    (tie_N23_y (tri z z y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y x y))
    (tie_N23_y z z y (tri y x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x y)
    (tie_N23_x (tri z y y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x y))
    (tie_N23_y z y y (tri x x y)))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmF_z tie_pmB_z in
/-- `xxxxxxz ~ yyyxyyy`: the chain `zzxxxxxxz ~ zzyyyxyyy`, then the pull-back in front along the doubled `z` -/
theorem t_xxxxxxz_yyyxyyy :
    R (tri x x (tri x x (tri x x z)))
      (tri y y (tri y x (tri y y y))) :=
  (tie_pbF_z (R := R) tie_N23_y tie_pmF_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x z z (tri x x x) (tri x x z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_x x x x (tri x x z)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxyx_zxxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x z x (tri x y x) (tri x x z))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y x x x (tri x x z))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxzz_yxxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x z x x x)
    (tie_N23_x z x x x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z x x) x x (tri x z z))
    (tie_N23_x (tri z x x) x x (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x z x x (tri x x (tri x z z)))
    (tie_N23_x z x x (tri x x (tri x z z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxyx_zxxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x y x)
    (tie_N23_x x x y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x x x) y x (tri x z z))
    (tie_N23_x (tri x x x) y x (tri x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x y (tri x x (tri x z z)))
    (tie_N23_x x x y (tri x x (tri x z z))))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxxzzz_xyxxxzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_z)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x x) x z z)
    (tie_N23_z (tri x x x) x z z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x x (tri z z z))
    (tie_N23_x x x x (tri z z z))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri (tri x x x) x z) z y y)
    (tie_N23_z (tri (tri x x x) x z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x x) x z (tri z y y))
    (tie_N23_z (tri x x x) x z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x x (tri z z (tri z y y)))
    (tie_N23_x x x x (tri z z (tri z y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (t_xxxxzzz_zyyyxxy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_cB_z tie_pmF_y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x y)
    (tie_N23_x (tri z y y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x y))
    (tie_N23_y z y y (tri x x y))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri (tri z y y) y x) x y y)
    (tie_N23_y (tri (tri z y y) y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x (tri y y y))
    (tie_N23_x (tri z y y) y x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x (tri y y y)))
    (tie_N23_y z y y (tri x x (tri y y y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x (tri y y y))
    (tie_N23_x (tri z y y) y x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x (tri y y y)))
    (tie_N23_y z y y (tri x x (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_cB_y z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y x (tri y y y))
    (tie_N23_y (tri z z y) y x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y x (tri y y y)))
    (tie_N23_y z z y (tri y x (tri y y y)))))))))))))

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_y in
/-- `yyyxxyy ~ zyyyxyy`: the chain `yyyyyxxyy ~ yyzyyyxyy`, then the pull-back in front along the doubled `y` -/
theorem t_yyyxxyy_zyyyxyy :
    R (tri y y (tri y x (tri x y y)))
      (tri z y (tri y y (tri x y y))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y y (tri y y x) (tri x y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y y y x (tri x y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cB_y y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri y y y) (tri x y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y z y y (tri x y y))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z in
/-- `xxxxxxy ~ yyyyyyy`: the chain `zzxxxxxxy ~ zzyyyyyyy`, then the pull-back in front along the doubled `z` -/
theorem t_xxxxxxy_yyyyyyy :
    R (tri x x (tri x x (tri x x y)))
      (tri y y (tri y y (tri y y y))) :=
  (tie_pbF_z (R := R) tie_N23_y tie_pmF_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x z z (tri x x x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_x x x x (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxyx_zxxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x z x (tri x y x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_y x x x (tri x x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxzy_yxxxy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x z x x x)
    (tie_N23_x z x x x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z x x) x x (tri x z y))
    (tie_N23_x (tri z x x) x x (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x z x x (tri x x (tri x z y)))
    (tie_N23_x z x x (tri x x (tri x z y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxyx_zxxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x y x)
    (tie_N23_x x x y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x x x) y x (tri x z y))
    (tie_N23_x (tri x x x) y x (tri x z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x y (tri x x (tri x z y)))
    (tie_N23_x x x y (tri x x (tri x z y))))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxxzzy_xyxxxzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_pmF_y tie_pmB_y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x x x) x x z)
    (tie_N23_x (tri x x x) x x z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x x (tri x x z))
    (tie_N23_x x x x (tri x x z))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri (tri x x x) x x) x z y)
    (tie_N23_z (tri (tri x x x) x x) x z y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x x x) x x (tri z z y))
    (tie_N23_x (tri x x x) x x (tri z z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x x (tri x x (tri z z y)))
    (tie_N23_x x x x (tri x x (tri z z y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (t_xxxxxxz_yyyxyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmF_z tie_pmB_z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y y y) x y y)
    (tie_N23_y (tri y y y) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y x (tri y y y))
    (tie_N23_y y y x (tri y y y))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri (tri y y y) x y) y z y)
    (tie_N23_y (tri (tri y y y) x y) y z y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y y y) x y (tri y z y))
    (tie_N23_y (tri y y y) x y (tri y z y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y x (tri y y (tri y z y)))
    (tie_N23_y y y x (tri y y (tri y z y)))))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_F_xyyy y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri y y y) x y y)
    (tie_N23_x (tri y y y) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y x (tri x y y))
    (tie_N23_y y y x (tri x y y))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri (tri y y y) x x) y y y)
    (tie_N23_y (tri (tri y y y) x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri y y y) x y (tri y y y))
    (tie_N23_x (tri y y y) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y x (tri x y (tri y y y)))
    (tie_N23_y y y x (tri x y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (t_yyyxxyy_zyyyxyy (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y y y)
    (tie_N23_x (tri z y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x y y))
    (tie_N23_y z y y (tri x y y))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri (tri z y y) y x) y y y)
    (tie_N23_y (tri (tri z y y) y x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y y (tri y y y))
    (tie_N23_x (tri z y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x y (tri y y y)))
    (tie_N23_y z y y (tri x y (tri y y y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y y (tri y y y))
    (tie_N23_x (tri z y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x y (tri y y y)))
    (tie_N23_y z y y (tri x y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_cB_y z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y y (tri y y y))
    (tie_N23_y (tri z z y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y y (tri y y y)))
    (tie_N23_y z z y (tri y y (tri y y y)))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y in
/-- `yyxxxxy ~ yyxzxxx`: the chain `yyyyxxxxy ~ yyyyxzxxx`, then the pull-back in front along the doubled `y` -/
theorem t_yyxxxxy_yyxzxxx :
    R (tri y y (tri x x (tri x x y)))
      (tri y y (tri x z (tri x x x))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri y y y) y x (tri x x y))
    (tie_N23_x (tri y y y) y x (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y (tri x x (tri x x y)))
    (tie_N23_y y y y (tri x x (tri x x y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_cB_y y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y z y) y x (tri x x y))
    (tie_N23_y (tri y z y) y x (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y (tri y x (tri x x y)))
    (tie_N23_y y z y (tri y x (tri x x y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y z (tri y y x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x (tri x x y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cB_y z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y z (tri y y y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y (tri x x y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x y)
    (tie_N23_x (tri z y y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x y))
    (tie_N23_y z y y (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_cB_y z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y x y)
    (tie_N23_y (tri z z y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y x y))
    (tie_N23_y z z y (tri y x y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y z z (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_cB_y z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z z z (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z z z z y)
    (tie_N23_z z z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y z (tri z z y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_z z z y (tri y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_cB_z z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z z x z z)
    (tie_N23_z z x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y z (tri z z z) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_z x z z (tri y y y))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x z (tri y y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y x z (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x z y y)
    (tie_N23_y x z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z y) y x x)
    (tie_N23_y (tri x z y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x z y (tri y x x))
    (tie_N23_y x z y (tri y x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x y y x)
    (tie_N23_y x y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x y y) y x x)
    (tie_N23_x (tri x y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y x y y (tri x x x))
    (tie_N23_y x y y (tri x x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_F_xyyy (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y z y) y z (tri x x x))
    (tie_N23_y (tri y z y) y z (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y (tri y z (tri x x x)))
    (tie_N23_y y z y (tri y z (tri x x x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri y y y) y z (tri x x x))
    (tie_N23_x (tri y y y) y z (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y (tri x z (tri x x x)))
    (tie_N23_y y y y (tri x z (tri x x x))))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y in
/-- `xxxxy ~ xzxxx`: the chain `yyxxxxy ~ yyxzxxx`, then the pull-back in front along the doubled `y` -/
theorem t_xxxxy_xzxxx :
    R (tri x x (tri x x y))
      (tri x z (tri x x x)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (t_yyxxxxy_yyxzxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y in
/-- `xxxzzzx ~ yyxxxzx`: the chain `yyxxxzzzx ~ yyyyxxxzx`, then the pull-back in front along the doubled `y` -/
theorem t_xxxzzzx_yyxxxzx :
    R (tri x x (tri x z (tri z z x)))
      (tri y y (tri x x (tri x z x))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y x)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y x)
    (tie_N23_z (tri x x z) z y x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y x))
    (tie_N23_z x x z (tri z y x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y x)
    (tie_N23_y (tri x z z) z y x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y x))
    (tie_N23_z x z z (tri y y x))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri z z z) (tri y y x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z x z z (tri y y x))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_F_yzzz y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y z (tri z x y) (tri y y x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_x z z y (tri y y x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_F_xyyy x)))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y z x)
    (tie_N23_y (tri z z y) y z x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y z x))
    (tie_N23_y z z y (tri y z x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y z x)
    (tie_N23_x (tri z y y) y z x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x z x))
    (tie_N23_y z y y (tri x z x))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y z (tri y y y) (tri x z x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y (tri x z x))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y z (tri y y x) (tri x z x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x (tri x z x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri y z y) y x (tri x z x))
    (tie_N23_y (tri y z y) y x (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y (tri y x (tri x z x)))
    (tie_N23_y y z y (tri y x (tri x z x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri y y y) y x (tri x z x))
    (tie_N23_x (tri y y y) y x (tri x z x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y (tri x x (tri x z x)))
    (tie_N23_y y y y (tri x x (tri x z x)))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_cB_z tie_pmF_y in
/-- `xxxzzzx ~ yyyxxxx`: the chain `yyxxxzzzx ~ yyyyyxxxx`, then the pull-back in front along the doubled `y` -/
theorem t_xxxzzzx_yyyxxxx :
    R (tri x x (tri x z (tri z z x)))
      (tri y y (tri y x (tri x x x))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri z z z) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z x z z x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z x x (tri z z y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_z z z y x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z z)
    (tie_N23_z x x z z))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z (tri x x z) z y x)
    (tie_N23_z (tri x x z) z y x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x x z (tri z y x))
    (tie_N23_z x x z (tri z y x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z y)
    (tie_N23_z x z z y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri x z z) z y x)
    (tie_N23_y (tri x z z) z y x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z x z z (tri y y x))
    (tie_N23_z x z z (tri y y x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y x z z)
    (tie_N23_z y x z z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri z z z) (tri y y x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z x z z (tri y y x))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_z y z z y)
    (tie_N23_z y z z y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri z z y) (tri y y x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_z z z y (tri y y x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z z z (tri y y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y z y y x)))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y z z (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) z) (tie_N23_y y y x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri z z y) y x x)
    (tie_N23_y (tri z z y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z z y (tri y x x))
    (tie_N23_y z z y (tri y x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri z y y) y x x)
    (tie_N23_x (tri z y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y z y y (tri x x x))
    (tie_N23_y z y y (tri x x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_z y y (tri y y y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y z y y (tri x x x))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cB_y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y y (tri y y x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y y y x (tri x x x)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y in
/-- `xxxzx ~ yxxxx`: the chain `yyxxxzx ~ yyyxxxx`, then the pull-back in front along the doubled `y` -/
theorem t_xxxzx_yxxxx :
    R (tri x x (tri x z x))
      (tri y x (tri x x x)) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxzzzx_yyxxxzx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y))
    (t_xxxzzzx_yyyxxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_cB_z tie_pmF_y)))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z in
/-- `y.y^6 ~ y.x^6` -/
theorem k_sqF_y_x :
    R (tri y y (tri y y (tri y y y)))
      (tri y x (tri x x (tri x x x))) :=
  (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxxxxy_yyyyyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (t_xxxxy_xzxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x z x)
    (tie_N23_x x x z x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri x x x) z x x)
    (tie_N23_x (tri x x x) z x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x x x z (tri x x x))
    (tie_N23_x x x z (tri x x x))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (t_xxxzx_yxxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x y x x x)
    (tie_N23_x y x x x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri y x x) x x x)
    (tie_N23_x (tri y x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x y x x (tri x x x))
    (tie_N23_x y x x (tri x x x)))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z in
/-- the square in front of every word, `y^6.w ~ x^6.w`: `y.y^6 ~ y.x^6` behind `y`, then the pull-back in front along `yy` -/
theorem sqF_y_x (w : Word) :
    R (tri y y (tri y y (tri y y w)))
      (tri x x (tri x x (tri x x w))) :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y y (tri y y (tri y y y)) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y y (tri y y y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y y y y w))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (k_sqF_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) w))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x y y (tri x x (tri x x x)) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_x x x x w))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z in
/-- the pull-back in front along `xx`: `xx.u ~ xx.v` behind `x^4`, the square at `u` and at `v`, then the pull-back in front along `yy` three times -/
theorem tie_pbF_x {u v : Word} (h1 : R (tri x x u) (tri x x v)) :
    R u v :=
  (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_pbF_y (R := R) tie_N23_y tie_pmF_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (sqF_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z u)
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) h1))
    (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (sqF_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z v)))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z in
/-- `y^6.y ~ x^6.y` -/
theorem k_sqB_y_x :
    R (tri y y (tri y y (tri y y y)))
      (tri x x (tri x x (tri x x y))) :=
  (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (t_xxxxxxy_yyyyyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z in
/-- the square behind every word, `w.y^6 ~ w.x^6`: `y^6.y ~ x^6.y` in front of `y`, then the pull-back behind along `yy` -/
theorem sqB_y_x (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w x x) x x) x x) :=
  (tie_pbB_y (R := R) tie_N23_y tie_pmF_y tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y w y y y)
    (tie_N23_y w y y y)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y w y y y)
    (tie_N23_y w y y y))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y)))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri (tri w y y) y y) y y y)
    (tie_N23_y (tri (tri w y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y (tri w y y) y y (tri y y y))
    (tie_N23_y (tri w y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_y w y y (tri y y (tri y y y)))
    (tie_N23_y w y y (tri y y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y w y (tri y y (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) w) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_y y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) (tie_N23_y y y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) w) (k_sqB_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x w x (tri x x (tri x x y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) w) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N23_x x x (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) (tie_N23_x x x y y)))))))
    (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x w x x x)
    (tie_N23_x w x x x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x w x x x)
    (tie_N23_x w x x x))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri w x x) x x x)
    (tie_N23_x (tri w x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x w x x (tri x x x))
    (tie_N23_x w x x (tri x x x)))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri w x x) x x x)
    (tie_N23_x (tri w x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x w x x (tri x x x))
    (tie_N23_x w x x (tri x x x))))) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y) ((tie_refl (R := R) tie_N23_y tie_pmF_y) y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri (tri w x x) x x) x y y)
    (tie_N23_x (tri (tri w x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x (tri w x x) x x (tri x y y))
    (tie_N23_x (tri w x x) x x (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_N12_x w x x (tri x x (tri x y y)))
    (tie_N23_x w x x (tri x x (tri x y y))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z in
/-- the pull-back behind along `xx`: `u.xx ~ v.xx` in front of `x^4`, the square at `u` and at `v`, then the pull-back behind along `yy` three times -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (tie_pbB_y (R := R) tie_N23_y tie_pmF_y tie_pmB_y (tie_pbB_y (R := R) tie_N23_y tie_pmF_y tie_pmB_y (tie_pbB_y (R := R) tie_N23_y tie_pmF_y tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (sqB_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z u)
    (tie_trans (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (tie_cong (tie_cong h1 ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x)) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x) ((tie_refl (R := R) tie_N23_y tie_pmF_y) x))
    (tie_back (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) (sqB_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_cB_z tie_pmF_y tie_pmB_y tie_pmF_z tie_pmB_z v)))))))

end

end Seven

/-! ## Row3_x

Assumed: the congruence (+1) and the triplet at three frames of the map in a row, each instance written out,
with the nesting at a letter as the law's two lines: frame 0 (in front, `x y z`), the nesting at `x`, the
clause `z.xxx.w ~ xxx.y.w`; frame 1 (behind, `y z x`), the nesting at `y`, the pull-back with the meet behind
along `yy`, the clause `w.yyy.x ~ w.z.yyy`; frame 2 (in front, `z x y`), the nesting at `z`, the clause
`y.zzz.w ~ zzz.x.w`; and of the two pull-backs with the meet in front, the one along `xx` alone.
Twelve. The one along `zz` is left out. Recovered, as the law writes them, the law's twelve rules that
are not assumed, the pull-back along it among them: the twelve carry the twenty-one.
-/

namespace Row3_x

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_cB_y : ∀ (w : Word), R (tri (tri w y y) y x) (tri (tri w z y) y y))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pmF_x : ∀ {s u v : Word}, R s (tri x x u) → R s (tri x x v) → R u v)
  (tie_pmB_y : ∀ {s u v : Word}, R s (tri u y y) → R s (tri v y y) → R u v)

include tie_N23_x tie_pmF_x in
/-- reflexivity: the nesting `[x [x x x] w] ~ [x x [x x w]]` at `x` read twice at the pull-back with the meet along `xx` gives `[x x w] ~ [x x w]`, and that read twice gives `w ~ w` -/
theorem tie_refl (w : Word) :
    R w w :=
  (tie_pmF_x (tie_pmF_x (tie_N23_x x x x w) (tie_N23_x x x x w)) (tie_pmF_x (tie_N23_x x x x w) (tie_N23_x x x x w)))

include tie_cong tie_N23_x tie_pmF_x in
/-- the meet: both ties put behind `xx` by the congruence, then the pull-back with the meet along `xx` -/
theorem tie_meet {s a c : Word} (h1 : R s a) (h2 : R s c) :
    R a c :=
  (tie_pmF_x (tie_cong (tie_refl (R := R) tie_N23_x tie_pmF_x x) (tie_refl (R := R) tie_N23_x tie_pmF_x x) h1) (tie_cong (tie_refl (R := R) tie_N23_x tie_pmF_x x) (tie_refl (R := R) tie_N23_x tie_pmF_x x) h2))

include tie_N23_x tie_pmF_x in
/-- the pull-back in front along `xx`: the pull-back with the meet at the word `[x x u]` itself -/
theorem tie_pbF_x {u v : Word} (h1 : R (tri x x u) (tri x x v)) :
    R u v :=
  (tie_pmF_x (tie_refl (R := R) tie_N23_x tie_pmF_x (tri x x u)) h1)

include tie_N23_x tie_pmF_x tie_pmB_y in
/-- the pull-back behind along `yy`: the pull-back with the meet behind at `[u y y]` itself -/
theorem tie_pbB_y {u v : Word} (h1 : R (tri u y y) (tri v y y)) :
    R u v :=
  (tie_pmB_y (tie_refl (R := R) tie_N23_x tie_pmF_x (tri u y y)) h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxxzyy ~ xyxxxyy`: the chain `xxxxzyyyy ~ xyxxxyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxzyy_xyxxxyy :
    R (tri x x (tri x x (tri z y y)))
      (tri x y (tri x x (tri x y y))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) x y y)
    (tie_N23_z (tri x x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri z y y))
    (tie_N23_x x x x (tri z y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x x x) x z) y y y)
    (tie_N23_y (tri (tri x x x) x z) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) x y (tri y y y))
    (tie_N23_z (tri x x x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri z y (tri y y y)))
    (tie_N23_x x x x (tri z y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x x (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y z y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y y y x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x y y) (tri y x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y (tri y x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri y x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x z (tri x x y) (tri y x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y (tri y x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri y x y))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x x y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x z (tri z x x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x z z x (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_yzzz x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x y (tri z z x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_z z z x (tri x x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_F_zxxx (tri y y y))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x y x) x y y)
    (tie_N23_x (tri x y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x y x (tri x y y))
    (tie_N23_x x y x (tri x y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x y x) x x) y y y)
    (tie_N23_y (tri (tri x y x) x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x y x) x y (tri y y y))
    (tie_N23_x (tri x y x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x y x (tri x y (tri y y y)))
    (tie_N23_x x y x (tri x y (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxxz ~ xyxxx`: the chain `xxxxzyy ~ xyxxxyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxz_xyxxx :
    R (tri x x (tri x x z))
      (tri x y (tri x x x)) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x z)
    (tie_N23_x x x x z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) x y y)
    (tie_N23_z (tri x x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri z y y))
    (tie_N23_x x x x (tri z y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxxzyy_xyxxxyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x y x x)
    (tie_N23_x x y x x))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x y x) x y y)
    (tie_N23_x (tri x y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x y x (tri x y y))
    (tie_N23_x x y x (tri x y y)))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `x.yxxx ~ x.xxxz` -/
theorem k_F_yxxx :
    R (tri x y (tri x x x))
      (tri x x (tri x x z)) :=
  (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxxz_xyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the clause `yxxx.w ~ xxxz.w` in front of every word: its closed tie behind `x`, then the pull-back in front along `xx` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_x y x x w))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (k_F_yxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) w))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x x z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_x x x z w))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxyyyy ~ zyyyzzz`: the chain `xxxyyyyyy ~ zyyyzzzyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxyyyy_zyyyzzz :
    R (tri x x (tri x y (tri y y y)))
      (tri z y (tri y y (tri z z z))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x x x) y y y)
    (tie_N23_y (tri x x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x y (tri y y y))
    (tie_N23_x x x y (tri y y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x x x) y y) y y y)
    (tie_N23_y (tri (tri x x x) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x x x) y y (tri y y y))
    (tie_N23_y (tri x x x) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x y (tri y y (tri y y y)))
    (tie_N23_x x x y (tri y y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri y y (tri y y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y (tri y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y (tri y y y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z z z (tri z x x) (tri x y y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x z z x (tri x y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_yzzz x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z z y (tri z z x) (tri x y y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_z z z x (tri x y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_yzzz (tri x y y))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z y z (tri z x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x z z y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_yzzz y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z y y (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_z z z y y)))))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri z y y) y z z)
    (tie_N23_z (tri z y y) y z z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y (tri z z z))
    (tie_N23_y z y y (tri z z z))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri (tri z y y) y z) z y y)
    (tie_N23_z (tri (tri z y y) y z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri z y y) y z (tri z y y))
    (tie_N23_z (tri z y y) y z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y (tri z z (tri z y y)))
    (tie_N23_y z y y (tri z z (tri z y y)))))))))))

include tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_pmF_x in
/-- `yyyxxxz ~ zyyyxxz`: the chain `xxyyyxxxz ~ xxzyyyxxz`, then the pull-back in front along the doubled `x` -/
theorem t_yyyxxxz_zyyyxxz :
    R (tri y y (tri y x (tri x x z)))
      (tri z y (tri y y (tri x x z))) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri y y x) (tri x x z))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y y y x (tri x x z))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_cB_y x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x x (tri y y y) (tri x x z))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y z y y (tri x x z))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxzzyy ~ yxxxzyy`: the chain `xxxzzyyyy ~ yxxxzyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxzzyy_yxxxzyy :
    R (tri x x (tri x z (tri z y y)))
      (tri y x (tri x x (tri z y y))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z y y)
    (tie_N23_z (tri x x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z y y))
    (tie_N23_x x x z (tri z y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x x x) z z) y y y)
    (tie_N23_y (tri (tri x x x) z z) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z y (tri y y y))
    (tie_N23_z (tri x x x) z y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z y (tri y y y)))
    (tie_N23_x x x z (tri z y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x z (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y z y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x z (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y y y x y)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x z y) y x y)
    (tie_N23_y (tri x z y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y (tri y x y))
    (tie_N23_y x z y (tri y x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x y y) y x y)
    (tie_N23_x (tri x y y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri x x y))
    (tie_N23_y x y y (tri x x y))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri y y (tri x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y (tri x x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_yzzz (tri x x (tri x x y))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx (tri y x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x y z (tri x x y) (tri y x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y (tri y x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri y x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x y x (tri x y y) (tri y x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y (tri y x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y y y x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_cB_y x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x x (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y z y y y)))))))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri y x x) x y y)
    (tie_N23_z (tri y x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x (tri z y y))
    (tie_N23_x y x x (tri z y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri y x x) x z) y y y)
    (tie_N23_y (tri (tri y x x) x z) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri y x x) x y (tri y y y))
    (tie_N23_z (tri y x x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x (tri z y (tri y y y)))
    (tie_N23_x y x x (tri z y (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxzz ~ yxxxz`: the chain `xxxzzyy ~ yxxxzyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxzz_yxxxz :
    R (tri x x (tri x z z))
      (tri y x (tri x x z)) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z z)
    (tie_N23_x x x z z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z y y)
    (tie_N23_z (tri x x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z y y))
    (tie_N23_x x x z (tri z y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxzzyy_yxxxzyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x z)
    (tie_N23_x y x x z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri y x x) x y y)
    (tie_N23_z (tri y x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x (tri z y y))
    (tie_N23_x y x x (tri z y y)))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xyyyyyy ~ xzzzzzz`: the chain `xxxyyyyyy ~ xxxzzzzzz`, then the pull-back in front along the doubled `x` -/
theorem t_xyyyyyy_xzzzzzz :
    R (tri x y (tri y y (tri y y y)))
      (tri x z (tri z z (tri z z z))) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri y y (tri y y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y (tri y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (t_xxxyyyy_zyyyzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_pmF_x tie_pmB_y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z z z (tri y y y) (tri z z z))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y z y y (tri z z z))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y z z (tri y y x) (tri z z z))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y y y x (tri z z z)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri z z y) y x (tri z z z))
    (tie_N23_y (tri z z y) y x (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y (tri y x (tri z z z)))
    (tie_N23_y z z y (tri y x (tri z z z))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri z y y) y x (tri z z z))
    (tie_N23_x (tri z y y) y x (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y (tri x x (tri z z z)))
    (tie_N23_y z y y (tri x x (tri z z z)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri z y y) y x z)
    (tie_N23_x (tri z y y) y x z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y (tri x x z))
    (tie_N23_y z y y (tri x x z))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri (tri z y y) y x) x z z)
    (tie_N23_z (tri (tri z y y) y x) x z z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri z y y) y x (tri z z z))
    (tie_N23_x (tri z y y) y x (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y (tri x x (tri z z z)))
    (tie_N23_y z y y (tri x x (tri z z z))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_yyyxxxz_zyyyxxz (R := R) tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_pmF_x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y y) x x z)
    (tie_N23_x (tri y y y) x x z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y y y x (tri x x z))
    (tie_N23_y y y x (tri x x z))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri (tri y y y) x x) x z z)
    (tie_N23_z (tri (tri y y y) x x) x z z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y y) x x (tri z z z))
    (tie_N23_x (tri y y y) x x (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y y y x (tri x x (tri z z z)))
    (tie_N23_y y y x (tri x x (tri z z z))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x z)
    (tie_N23_x y x x z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri y x x) x z z)
    (tie_N23_z (tri y x x) x z z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x (tri z z z))
    (tie_N23_x y x x (tri z z z))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxzz_yxxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z z)
    (tie_N23_x x x z z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z z z)
    (tie_N23_z (tri x x x) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z z z))
    (tie_N23_x x x z (tri z z z))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x y y (tri x x z) (tri z z z))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_x x x z (tri z z z)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxzz_yxxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x y x (tri x z z) (tri z z z))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_z x x z (tri z z z))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x z)
    (tie_N23_x y x x z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri y x x) x z (tri z z z))
    (tie_N23_z (tri y x x) x z (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x (tri z z (tri z z z)))
    (tie_N23_x y x x (tri z z (tri z z z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxzz_yxxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z z)
    (tie_N23_x x x z z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z z (tri z z z))
    (tie_N23_z (tri x x x) z z (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z z (tri z z z)))
    (tie_N23_x x x z (tri z z (tri z z z)))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pmF_x tie_pmB_y in
/-- `xxxxxyy ~ xxzzxxx`: the chain `xxxxxyyyy ~ xxzzxxxyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxxyy_xxzzxxx :
    R (tri x x (tri x x (tri x y y)))
      (tri x x (tri z z (tri x x x))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x x x) x y y)
    (tie_N23_x (tri x x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri x y y))
    (tie_N23_x x x x (tri x y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x x x) x x) y y y)
    (tie_N23_y (tri (tri x x x) x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x x x) x y (tri y y y))
    (tie_N23_x (tri x x x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri x y (tri y y y)))
    (tie_N23_x x x x (tri x y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri y y y))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y y)))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x x z) z x x)
    (tie_N23_x (tri x x z) z x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z x x z (tri x x x))
    (tie_N23_z x x z (tri x x x))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri (tri x x z) z x) x y y)
    (tie_N23_x (tri (tri x x z) z x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x x z) z x (tri x y y))
    (tie_N23_x (tri x x z) z x (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z x x z (tri x x (tri x y y)))
    (tie_N23_z x x z (tri x x (tri x y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxzzyy ~ yyxxxyy`: the chain `xxxzzyyyy ~ yyxxxyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxzzyy_yyxxxyy :
    R (tri x x (tri x z (tri z y y)))
      (tri y y (tri x x (tri x y y))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z y y)
    (tie_N23_z (tri x x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z y y))
    (tie_N23_x x x z (tri z y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x x x) z z) y y y)
    (tie_N23_y (tri (tri x x x) z z) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z y (tri y y y))
    (tie_N23_z (tri x x x) z y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z y (tri y y y)))
    (tie_N23_x x x z (tri z y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x z (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y z y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x z (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y y y x y)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x z y) y x y)
    (tie_N23_y (tri x z y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y (tri y x y))
    (tie_N23_y x z y (tri y x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x y y) y x y)
    (tie_N23_x (tri x y y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri x x y))
    (tie_N23_y x y y (tri x x y))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri y y (tri x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y (tri x x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_yzzz (tri x x (tri x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z y z (tri z x x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x z z x (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_yzzz x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z y y (tri z z x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_z z z x (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_F_zxxx (tri y y y)))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y x) x y y)
    (tie_N23_x (tri y y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y y x (tri x y y))
    (tie_N23_x y y x (tri x y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri y y x) x x) y y y)
    (tie_N23_y (tri (tri y y x) x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y x) x y (tri y y y))
    (tie_N23_x (tri y y x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y y x (tri x y (tri y y y)))
    (tie_N23_x y y x (tri x y (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxzz ~ yyxxx`: the chain `xxxzzyy ~ yyxxxyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxzz_yyxxx :
    R (tri x x (tri x z z))
      (tri y y (tri x x x)) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z z)
    (tie_N23_x x x z z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z y y)
    (tie_N23_z (tri x x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z y y))
    (tie_N23_x x x z (tri z y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxzzyy_yyxxxyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y y x x)
    (tie_N23_x y y x x))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y x) x y y)
    (tie_N23_x (tri y y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y y x (tri x y y))
    (tie_N23_x y y x (tri x y y)))))))))

include tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_pmF_x in
/-- `yyyxxxx ~ zyyyxxx`: the chain `xxyyyxxxx ~ xxzyyyxxx`, then the pull-back in front along the doubled `x` -/
theorem t_yyyxxxx_zyyyxxx :
    R (tri y y (tri y x (tri x x x)))
      (tri z y (tri y y (tri x x x))) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri y y x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y y y x (tri x x x))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_cB_y x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x x (tri y y y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y z y y (tri x x x))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxxxxy ~ zzzzzzy`: the chain `xxxxxxyyy ~ zzzzzzyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxxxy_zzzzzzy :
    R (tri x x (tri x x (tri x x y)))
      (tri z z (tri z z (tri z z y))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x x x) x x y)
    (tie_N23_x (tri x x x) x x y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri x x y))
    (tie_N23_x x x x (tri x x y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x x x) x x) x y y)
    (tie_N23_y (tri (tri x x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x x x) x x (tri y y y))
    (tie_N23_x (tri x x x) x x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri x x (tri y y y)))
    (tie_N23_x x x x (tri x x (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z z)
    (tie_N23_x x x z z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z x (tri x x y))
    (tie_N23_z (tri x x x) z x (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z x (tri x x y)))
    (tie_N23_x x x z (tri z x (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (t_xxxzz_yxxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x z)
    (tie_N23_x y x x z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri y x x) x x (tri x x y))
    (tie_N23_z (tri y x x) x x (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x (tri z x (tri x x y)))
    (tie_N23_x y x x (tri z x (tri x x y))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_F_zxxx y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (t_xxxxxyy_xxzzxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pmF_x tie_pmB_y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x y x (tri x z z) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_z x x z (tri x x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (t_xxxzz_yyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y y y (tri x x x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_x y x x (tri x x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y y) x x x)
    (tie_N23_x (tri y y y) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y y y x (tri x x x))
    (tie_N23_y y y x (tri x x x))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri (tri y y y) x x) x x x)
    (tie_N23_x (tri (tri y y y) x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y y) x x (tri x x x))
    (tie_N23_x (tri y y y) x x (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y y y x (tri x x (tri x x x)))
    (tie_N23_y y y x (tri x x (tri x x x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (t_yyyxxxx_zyyyxxx (R := R) tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_pmF_x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri z y y) y x x)
    (tie_N23_x (tri z y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y (tri x x x))
    (tie_N23_y z y y (tri x x x))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri (tri z y y) y x) x x x)
    (tie_N23_x (tri (tri z y y) y x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri z y y) y x (tri x x x))
    (tie_N23_x (tri z y y) y x (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y (tri x x (tri x x x)))
    (tie_N23_y z y y (tri x x (tri x x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri z y y) y x (tri x x x))
    (tie_N23_x (tri z y y) y x (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y (tri x x (tri x x x)))
    (tie_N23_y z y y (tri x x (tri x x x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_cB_y z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri z z y) y x (tri x x x))
    (tie_N23_y (tri z z y) y x (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y (tri y x (tri x x x)))
    (tie_N23_y z z y (tri y x (tri x x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y z z (tri y y x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y y y x (tri x x x))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_cB_y z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z z z (tri y y y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y z y y (tri x x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri z y y) y x x)
    (tie_N23_x (tri z y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y (tri x x x))
    (tie_N23_y z y y (tri x x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_cB_y z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri z z y) y x x)
    (tie_N23_y (tri z z y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y (tri y x x))
    (tie_N23_y z z y (tri y x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y z z (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y y y x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_cB_y z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z z z (tri y y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y z y y x)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y z)
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y))))))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri z z z) z z y)
    (tie_N23_z (tri z z z) z z y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z z z z (tri z z y))
    (tie_N23_z z z z (tri z z y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri z z z) z z) z y y)
    (tie_N23_y (tri (tri z z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri z z z) z z (tri y y y))
    (tie_N23_z (tri z z z) z z (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z z z z (tri z z (tri y y y)))
    (tie_N23_z z z z (tri z z (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxxxxx ~ xyyyyyy`: the chain `xxxxxxxyy ~ xyyyyyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxxxx_xyyyyyy :
    R (tri x x (tri x x (tri x x x)))
      (tri x y (tri y y (tri y y y))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x x x) x x x)
    (tie_N23_x (tri x x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri x x x))
    (tie_N23_x x x x (tri x x x))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri (tri x x x) x x) x y y)
    (tie_N23_x (tri (tri x x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x x x) x x (tri x y y))
    (tie_N23_x (tri x x x) x x (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri x x (tri x y y)))
    (tie_N23_x x x x (tri x x (tri x y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x x (tri x x y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_x x x y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (t_xxxxxxy_zzzzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x z (tri z z (tri z z y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z z z (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_z z z y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x z z) z z z)
    (tie_N23_z (tri x z z) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z x z z (tri z z z))
    (tie_N23_z x z z (tri z z z))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri (tri x z z) z z) z y y)
    (tie_N23_z (tri (tri x z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x z z) z z (tri z y y))
    (tie_N23_z (tri x z z) z z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z x z z (tri z z (tri z y y)))
    (tie_N23_z x z z (tri z z (tri z y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xyyyyyy_xzzzzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x y y) y y) y y y)
    (tie_N23_y (tri (tri x y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x y y) y y (tri y y y))
    (tie_N23_y (tri x y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri y y (tri y y y)))
    (tie_N23_y x y y (tri y y (tri y y y))))))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x y y) y y) y y y)
    (tie_N23_y (tri (tri x y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x y y) y y (tri y y y))
    (tie_N23_y (tri x y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri y y (tri y y y)))
    (tie_N23_y x y y (tri y y (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxyyyyy ~ xyyyzyy`: the chain `xxyyyyyyy ~ xyyyzyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxyyyyy_xyyyzyy :
    R (tri x x (tri y y (tri y y y)))
      (tri x y (tri y y (tri z y y))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x x y) y y y)
    (tie_N23_y (tri x x y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x x y (tri y y y))
    (tie_N23_y x x y (tri y y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x x y) y y) y y y)
    (tie_N23_y (tri (tri x x y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x x y) y y (tri y y y))
    (tie_N23_y (tri x x y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x x y (tri y y (tri y y y)))
    (tie_N23_y x x y (tri y y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri y y (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_y y y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (t_xyyyyyy_xzzzzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x x (tri z z (tri z z z)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z z z (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_z z z z y)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxxxxy_zzzzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x x x) x x x)
    (tie_N23_x (tri x x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri x x x))
    (tie_N23_x x x x (tri x x x))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri (tri x x x) x x) x x y)
    (tie_N23_x (tri (tri x x x) x x) x x y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x x x) x x (tri x x y))
    (tie_N23_x (tri x x x) x x (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri x x (tri x x y)))
    (tie_N23_x x x x (tri x x (tri x x y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (t_xxxxxxx_xyyyyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x y y) y y y)
    (tie_N23_y (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri y y y))
    (tie_N23_y x y y (tri y y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x y y) y y) y x y)
    (tie_N23_y (tri (tri x y y) y y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x y y) y y (tri y x y))
    (tie_N23_y (tri x y y) y y (tri y x y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri y y (tri y x y)))
    (tie_N23_y x y y (tri y y (tri y x y)))))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y y y (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_y y y x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_cB_y y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_y z y y y)))))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x y y) y y y)
    (tie_N23_z (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri z y y))
    (tie_N23_y x y y (tri z y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x y y) y z) y y y)
    (tie_N23_y (tri (tri x y y) y z) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x y y) y y (tri y y y))
    (tie_N23_z (tri x y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri z y (tri y y y)))
    (tie_N23_y x y y (tri z y (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxyyy ~ xyyyz`: the chain `xxyyyyy ~ xyyyzyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxyyy_xyyyz :
    R (tri x x (tri y y y))
      (tri x y (tri y y z)) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x x y y)
    (tie_N23_y x x y y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x x y) y y y)
    (tie_N23_y (tri x x y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x x y (tri y y y))
    (tie_N23_y x x y (tri y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxyyyyy_xyyyzyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y z)
    (tie_N23_y x y y z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x y y) y y y)
    (tie_N23_z (tri x y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri z y y))
    (tie_N23_y x y y (tri z y y)))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `x.xyyy ~ x.yyyz` -/
theorem k_F_xyyy :
    R (tri x x (tri y y y))
      (tri x y (tri y y z)) :=
  (t_xxyyy_xyyyz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the clause `xyyy.w ~ yyyz.w` in front of every word: its closed tie behind `x`, then the pull-back in front along `xx` -/
theorem tie_F_xyyy (w : Word) :
    R (tri x y (tri y y w)) (tri y y (tri y z w)) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri y y y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x y y w))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (k_F_xyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) w))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri y y z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y y y z w))))))

include tie_cong tie_N12_y tie_N23_x tie_N23_y tie_cB_y tie_pmF_x in
/-- `x.zyyy ~ x.yyyx` -/
theorem k_F_zyyy :
    R (tri x z (tri y y y))
      (tri x y (tri y y x)) :=
  (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x))))

include tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_pmF_x in
/-- the clause `zyyy.w ~ yyyx.w` in front of every word: its closed tie behind `x`, then the pull-back in front along `xx` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x x (tri y y y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y z y y w))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (k_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_x tie_N23_y tie_cB_y tie_pmF_x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) w))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri y y x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y y y x w))))))

include tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pmF_x tie_pmB_y in
/-- `yyyxxxy ~ yyyzxxx`: the chain `yyyxxxyyy ~ yyyzxxxyy`, then the pull-back behind along the doubled `y` -/
theorem t_yyyxxxy_yyyzxxx :
    R (tri y y (tri y x (tri x x y)))
      (tri y y (tri y z (tri x x x))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y y) x x y)
    (tie_N23_x (tri y y y) x x y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y y y x (tri x x y))
    (tie_N23_y y y x (tri x x y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri y y y) x x) x y y)
    (tie_N23_y (tri (tri y y y) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y y) x x (tri y y y))
    (tie_N23_x (tri y y y) x x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y y y x (tri x x (tri y y y)))
    (tie_N23_y y y x (tri x x (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x y x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x y z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y y))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y y) z x x)
    (tie_N23_x (tri y y y) z x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y y y z (tri x x x))
    (tie_N23_y y y z (tri x x x))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri (tri y y y) z x) x y y)
    (tie_N23_x (tri (tri y y y) z x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y y) z x (tri x y y))
    (tie_N23_x (tri y y y) z x (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y y y z (tri x x (tri x y y)))
    (tie_N23_y y y z (tri x x (tri x y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxyyyx ~ yxxxyyy`: the chain `xxxyyyxyy ~ yxxxyyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxyyyx_yxxxyyy :
    R (tri x x (tri x y (tri y y x)))
      (tri y x (tri x x (tri y y y))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x x x) y y x)
    (tie_N23_y (tri x x x) y y x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x y (tri y y x))
    (tie_N23_x x x y (tri y y x))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri (tri x x x) y y) y y y)
    (tie_N23_x (tri (tri x x x) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x x x) y y (tri x y y))
    (tie_N23_y (tri x x x) y y (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x y (tri y y (tri x y y)))
    (tie_N23_x x x y (tri y y (tri x y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri y y (tri x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) (tri x y y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y (tri x y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) (tri x y y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y (tri x y y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri x y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_yzzz (tri x x (tri x y y))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x y z (tri x x y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y (tri y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x y x (tri x y y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y (tri y y y)))))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri y x x) x y y)
    (tie_N23_y (tri y x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x (tri y y y))
    (tie_N23_x y x x (tri y y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri y x x) x y) y y y)
    (tie_N23_y (tri (tri y x x) x y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri y x x) x y (tri y y y))
    (tie_N23_y (tri y x x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x (tri y y (tri y y y)))
    (tie_N23_x y x x (tri y y (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxzy ~ yxxxy`: the chain `xxxzyyy ~ yxxxyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxzy_yxxxy :
    R (tri x x (tri x z y))
      (tri y x (tri x x y)) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z y)
    (tie_N23_x x x z y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x x x) z y y)
    (tie_N23_y (tri x x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri y y y))
    (tie_N23_x x x z (tri y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x)))))
    (t_xxxyyyx_yxxxyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_yzzz tie_pmF_x tie_pmB_y))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x y)
    (tie_N23_x y x x y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri y x x) x y y)
    (tie_N23_y (tri y x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y x x (tri y y y))
    (tie_N23_x y x x (tri y y y)))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxzzzy ~ yyxxxzy`: the chain `xxxzzzyyy ~ yyxxxzyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxzzzy_yyxxxzy :
    R (tri x x (tri x z (tri z z y)))
      (tri y y (tri x x (tri x z y))) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z z y)
    (tie_N23_z (tri x x x) z z y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z z y))
    (tie_N23_x x x z (tri z z y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri x x x) z z) z y y)
    (tie_N23_y (tri (tri x x x) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) z z (tri y y y))
    (tie_N23_z (tri x x x) z z (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x z (tri z z (tri y y y)))
    (tie_N23_x x x z (tri z z (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x z (tri y y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y z y y x)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x z (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_y y y x x)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri x z y) y x x)
    (tie_N23_y (tri x z y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y (tri y x x))
    (tie_N23_y x z y (tri y x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x y y) y x x)
    (tie_N23_x (tri x y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y (tri x x x))
    (tie_N23_y x y y (tri x x x)))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri y y (tri x x x))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y (tri x x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y (tri x x x))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri x x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_yzzz (tri x x (tri x x x))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z y z (tri z x x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x z z x (tri x x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_yzzz x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z y y (tri z z x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_z z z x (tri x x x))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx x)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y x))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y x))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_F_zxxx (tri y y x)))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x y y x)
    (tie_N23_y x y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cB_y x)
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y x z y y)
    (tie_N23_y x z y y))))))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y x) x z y)
    (tie_N23_x (tri y y x) x z y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y y x (tri x z y))
    (tie_N23_x y y x (tri x z y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri y y x) x x) z y y)
    (tie_N23_y (tri (tri y y x) x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri y y x) x z (tri y y y))
    (tie_N23_x (tri y y x) x z (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x y y x (tri x z (tri y y y)))
    (tie_N23_x y y x (tri x z (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxxzzz ~ xxxzzzy`: the chain `xxxxxxzzz ~ xxxxxzzzy`, then the pull-back in front along the doubled `x` -/
theorem t_xxxxzzz_xxxzzzy :
    R (tri x x (tri x x (tri z z z)))
      (tri x x (tri x z (tri z z y))) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x z)
    (tie_N23_x x x x z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri x x x) x z z)
    (tie_N23_z (tri x x x) x z z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x x x (tri z z z))
    (tie_N23_x x x x (tri z z z))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (t_xxxxz_xyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x y x x)
    (tie_N23_x x y x x))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri x y x) x z z)
    (tie_N23_x (tri x y x) x z z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x x y x (tri x z z))
    (tie_N23_x x y x (tri x z z))))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri x x (tri x z z)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x x z) z)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_x x x z z))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (t_xxxxz_xyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri x x x) z)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_x y x x z))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y x) (tri x x z))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x x (tri x x z)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x x) (tri x x z))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x x (tri x x z))))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (t_xxxxz_xyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z z (tri x x y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_x x x y (tri x x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x z x (tri x y y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x x y (tri x x x))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_F_zxxx (tri y y (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri y y y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y x y y (tri x x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (t_xxyyy_xyyyz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri y y z) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_y y y z (tri x x x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_yyyxxxy_yyyzxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pmF_x tie_pmB_y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxzy_yxxxy (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))))
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxzzzy_yyxxxzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxzzz ~ xzzzy`: the chain `xxxxzzz ~ xxxzzzy`, then the pull-back in front along the doubled `x` -/
theorem t_xxzzz_xzzzy :
    R (tri x x (tri z z z))
      (tri x z (tri z z y)) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (t_xxxxzzz_xxxzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `x.xzzz ~ x.zzzy` -/
theorem k_F_xzzz :
    R (tri x x (tri z z z))
      (tri x z (tri z z y)) :=
  (t_xxzzz_xzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the clause `xzzz.w ~ zzzy.w` in front of every word: its closed tie behind `x`, then the pull-back in front along `xx` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri z z z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_z x z z w))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (k_F_xzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) w))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x x (tri z z y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_z z z y w))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `x.x^6 ~ x.y^6` -/
theorem k_sqF_x_y :
    R (tri x x (tri x x (tri x x x)))
      (tri x y (tri y y (tri y y y))) :=
  (t_xxxxxxx_xyyyyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the square in front of every word, `x^6.w ~ y^6.w`: `x.x^6 ~ x.y^6` behind `x`, then the pull-back in front along `xx` -/
theorem sqF_x_y (w : Word) :
    R (tri x x (tri x x (tri x x w)))
      (tri y y (tri y y (tri y y w))) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x x (tri x x x)) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_x x x x w))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (k_sqF_x_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) w))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri y y (tri y y y)) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y y y (tri y y y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_y y y y w))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the pull-back in front along `yy`: `yy.u ~ yy.v` behind `y^4`, the square at `u` and at `v`, then the pull-back in front along `xx` three times -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (sqF_x_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y u)
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) h1))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (sqF_x_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y v)))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `x.x^6 ~ x.z^6` -/
theorem k_sqF_x_z :
    R (tri x x (tri x x (tri x x x)))
      (tri x z (tri z z (tri z z z))) :=
  (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxxxxx_xyyyyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)
    (t_xyyyyyy_xzzzzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the square in front of every word, `x^6.w ~ z^6.w`: `x.x^6 ~ x.z^6` behind `x`, then the pull-back in front along `xx` -/
theorem sqF_x_z (w : Word) :
    R (tri x x (tri x x (tri x x w)))
      (tri z z (tri z z (tri z z w))) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x x (tri x x x)) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_x x x x w))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (k_sqF_x_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) w))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x x (tri z z (tri z z z)) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z z z (tri z z z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_z z z z w))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the pull-back in front along `zz`: `zz.u ~ zz.v` behind `z^4`, the square at `u` and at `v`, then the pull-back in front along `xx` three times -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (sqF_x_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y u)
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) h1))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (sqF_x_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y v)))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xxxxxxy ~ yyyyyyy`: the chain `xxxxxxxxy ~ xxyyyyyyy`, then the pull-back in front along the doubled `x` -/
theorem t_xxxxxxy_yyyyyyy :
    R (tri x x (tri x x (tri x x y)))
      (tri y y (tri y y (tri y y y))) :=
  (tie_pbF_x (R := R) tie_N23_x tie_pmF_x (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (t_xxxxxxy_zzzzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z x x (tri z z (tri z z z)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z z z (tri z z z) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_z z z z y))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xyyyyyy_xzzzzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y x x (tri y y (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_y y y y y)))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `y^6.y ~ x^6.y` -/
theorem k_sqB_y_x :
    R (tri y y (tri y y (tri y y y)))
      (tri x x (tri x x (tri x x y))) :=
  (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxxxxy_yyyyyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the square behind every word, `w.y^6 ~ w.x^6`: `y^6.y ~ x^6.y` in front of `y`, then the pull-back behind along `yy` -/
theorem sqB_y_x (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w x x) x x) x x) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y w y y y)
    (tie_N23_y w y y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y w y y y)
    (tie_N23_y w y y y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y)))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri w y y) y y) y y y)
    (tie_N23_y (tri (tri w y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri w y y) y y (tri y y y))
    (tie_N23_y (tri w y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y w y y (tri y y (tri y y y)))
    (tie_N23_y w y y (tri y y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y w y (tri y y (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) w) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_y y y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) w) (k_sqB_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x w x (tri x x (tri x x y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) w) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_x x x (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) (tie_N23_x x x y y)))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x w x x x)
    (tie_N23_x w x x x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x w x x x)
    (tie_N23_x w x x x))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri w x x) x x x)
    (tie_N23_x (tri w x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x w x x (tri x x x))
    (tie_N23_x w x x (tri x x x)))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri w x x) x x x)
    (tie_N23_x (tri w x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x w x x (tri x x x))
    (tie_N23_x w x x (tri x x x))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri (tri w x x) x x) x y y)
    (tie_N23_x (tri (tri w x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri w x x) x x (tri x y y))
    (tie_N23_x (tri w x x) x x (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x w x x (tri x x (tri x y y)))
    (tie_N23_x w x x (tri x x (tri x y y))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the pull-back behind along `xx`: `u.xx ~ v.xx` in front of `x^4`, the square at `u` and at `v`, then the pull-back behind along `yy` three times -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (sqB_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y u)
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_cong h1 ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x) ((tie_refl (R := R) tie_N23_x tie_pmF_x) x))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (sqB_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y v)))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `y^6.y ~ z^6.y` -/
theorem k_sqB_y_z :
    R (tri y y (tri y y (tri y y y)))
      (tri z z (tri z z (tri z z y))) :=
  (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (t_xxxxxxy_yyyyyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))
    (t_xxxxxxy_zzzzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the square behind every word, `w.y^6 ~ w.z^6`: `y^6.y ~ z^6.y` in front of `y`, then the pull-back behind along `yy` -/
theorem sqB_y_z (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w z z) z z) z z) :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y w y y y)
    (tie_N23_y w y y y)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y w y y y)
    (tie_N23_y w y y y))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y)))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri (tri w y y) y y) y y y)
    (tie_N23_y (tri (tri w y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri w y y) y y (tri y y y))
    (tie_N23_y (tri w y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y w y y (tri y y (tri y y y)))
    (tie_N23_y w y y (tri y y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y w y (tri y y (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) w) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_y y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) (tie_N23_y y y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) w) (k_sqB_y_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z w z (tri z z (tri z z y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) w) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N23_z z z (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) (tie_N23_z z z y y)))))))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z w z z z)
    (tie_N23_z w z z z)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z w z z z)
    (tie_N23_z w z z z))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri w z z) z z z)
    (tie_N23_z (tri w z z) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z w z z (tri z z z))
    (tie_N23_z w z z (tri z z z)))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri w z z) z z z)
    (tie_N23_z (tri w z z) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z w z z (tri z z z))
    (tie_N23_z w z z (tri z z z))))) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri (tri w z z) z z) z y y)
    (tie_N23_z (tri (tri w z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z (tri w z z) z z (tri z y y))
    (tie_N23_z (tri w z z) z z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_z w z z (tri z z (tri z y y)))
    (tie_N23_z w z z (tri z z (tri z y y))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the pull-back behind along `zz`: `u.zz ~ v.zz` in front of `z^4`, the square at `u` and at `v`, then the pull-back behind along `yy` three times -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (sqB_y_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y u)
    (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong (tie_cong h1 ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z)) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z) ((tie_refl (R := R) tie_N23_x tie_pmF_x) z))
    (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (sqB_y_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x tie_pmB_y v)))))))

end

end Row3_x

/-! ## Row3_z

Assumed: the congruence (+1) and the triplet at three frames of the map in a row, each instance written out,
with the nesting at a letter as the law's two lines: frame 0 (in front, `x y z`), the nesting at `x`, the
clause `z.xxx.w ~ xxx.y.w`; frame 1 (behind, `y z x`), the nesting at `y`, the pull-back with the meet behind
along `yy`, the clause `w.yyy.x ~ w.z.yyy`; frame 2 (in front, `z x y`), the nesting at `z`, the clause
`y.zzz.w ~ zzz.x.w`; and of the two pull-backs with the meet in front, the one along `zz` alone.
Twelve. The one along `xx` is left out. Recovered, as the law writes them, the law's twelve rules that
are not assumed, the pull-back along it among them: the twelve carry the twenty-one.
-/

namespace Row3_z

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_cB_y : ∀ (w : Word), R (tri (tri w y y) y x) (tri (tri w z y) y y))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pmB_y : ∀ {s u v : Word}, R s (tri u y y) → R s (tri v y y) → R u v)
  (tie_pmF_z : ∀ {s u v : Word}, R s (tri z z u) → R s (tri z z v) → R u v)

include tie_N23_z tie_pmF_z in
/-- reflexivity: the nesting `[z [z z z] w] ~ [z z [z z w]]` at `z` read twice at the pull-back with the meet along `zz` gives `[z z w] ~ [z z w]`, and that read twice gives `w ~ w` -/
theorem tie_refl (w : Word) :
    R w w :=
  (tie_pmF_z (tie_pmF_z (tie_N23_z z z z w) (tie_N23_z z z z w)) (tie_pmF_z (tie_N23_z z z z w) (tie_N23_z z z z w)))

include tie_cong tie_N23_z tie_pmF_z in
/-- the meet: both ties put behind `zz` by the congruence, then the pull-back with the meet along `zz` -/
theorem tie_meet {s a c : Word} (h1 : R s a) (h2 : R s c) :
    R a c :=
  (tie_pmF_z (tie_cong (tie_refl (R := R) tie_N23_z tie_pmF_z z) (tie_refl (R := R) tie_N23_z tie_pmF_z z) h1) (tie_cong (tie_refl (R := R) tie_N23_z tie_pmF_z z) (tie_refl (R := R) tie_N23_z tie_pmF_z z) h2))

include tie_N23_z tie_pmF_z in
/-- the pull-back in front along `zz`: the pull-back with the meet at the word `[z z u]` itself -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (tie_pmF_z (tie_refl (R := R) tie_N23_z tie_pmF_z (tri z z u)) h1)

include tie_N23_z tie_pmB_y tie_pmF_z in
/-- the pull-back behind along `yy`: the pull-back with the meet behind at `[u y y]` itself -/
theorem tie_pbB_y {u v : Word} (h1 : R (tri u y y) (tri v y y)) :
    R u v :=
  (tie_pmB_y (tie_refl (R := R) tie_N23_z tie_pmF_z (tri u y y)) h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxyzyy ~ zyxxxyy`: the chain `xxxyzyyyy ~ zyxxxyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxyzyy_zyxxxyy :
    R (tri x x (tri x y (tri z y y)))
      (tri z y (tri x x (tri x y y))) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) y y y)
    (tie_N23_z (tri x x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x y (tri z y y))
    (tie_N23_x x x y (tri z y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri x x x) y z) y y y)
    (tie_N23_y (tri (tri x x x) y z) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) y y (tri y y y))
    (tie_N23_z (tri x x x) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x y (tri z y (tri y y y)))
    (tie_N23_x x x y (tri z y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z x y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_y z y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cB_y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y x y (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_y y y x y)))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri y y (tri y x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y y) (tri y x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y (tri y x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x y) (tri y x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y (tri y x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri y x y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x x y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri z x x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x z z x (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_yzzz x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z y (tri z z x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_z z z x (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_F_zxxx (tri y y y)))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y x) x y y)
    (tie_N23_x (tri z y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x z y x (tri x y y))
    (tie_N23_x z y x (tri x y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri z y x) x x) y y y)
    (tie_N23_y (tri (tri z y x) x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y x) x y (tri y y y))
    (tie_N23_x (tri z y x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x z y x (tri x y (tri y y y)))
    (tie_N23_x z y x (tri x y (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxyz ~ zyxxx`: the chain `xxxyzyy ~ zyxxxyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxyz_zyxxx :
    R (tri x x (tri x y z))
      (tri z y (tri x x x)) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x y z)
    (tie_N23_x x x y z))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) y y y)
    (tie_N23_z (tri x x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x y (tri z y y))
    (tie_N23_x x x y (tri z y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxyzyy_zyxxxyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z)
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x z y x x)
    (tie_N23_x z y x x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y x) x y y)
    (tie_N23_x (tri z y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x z y x (tri x y y))
    (tie_N23_x z y x (tri x y y)))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `z.yxxx ~ z.xxxz` -/
theorem k_F_yxxx :
    R (tri z y (tri x x x))
      (tri z x (tri x x z)) :=
  (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxyz_zyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx z)))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the clause `yxxx.w ~ xxxz.w` in front of every word: its closed tie behind `z`, then the pull-back in front along `zz` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x y x x w))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (k_F_yxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) w))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x z w))))))

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z in
/-- `yyyxxxz ~ zyyyxxz`: the chain `zzyyyxxxz ~ zzzyyyxxz`, then the pull-back in front along the doubled `z` -/
theorem t_yyyxxxz_zyyyxxz :
    R (tri y y (tri y x (tri x x z)))
      (tri z y (tri y y (tri x x z))) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri y y x) (tri x x z))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x (tri x x z))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x z)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri y y y) (tri x x z))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y (tri x x z))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxzzyy ~ yxxxzyy`: the chain `xxxzzyyyy ~ yxxxzyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxzzyy_yxxxzyy :
    R (tri x x (tri x z (tri z y y)))
      (tri y x (tri x x (tri z y y))) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) z y y)
    (tie_N23_z (tri x x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z (tri z y y))
    (tie_N23_x x x z (tri z y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri x x x) z z) y y y)
    (tie_N23_y (tri (tri x x x) z z) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) z y (tri y y y))
    (tie_N23_z (tri x x x) z y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z (tri z y (tri y y y)))
    (tie_N23_x x x z (tri z y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z x z (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y x z (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x y)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x z y y)
    (tie_N23_y x z y y))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri x z y) y x y)
    (tie_N23_y (tri x z y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x z y (tri y x y))
    (tie_N23_y x z y (tri y x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x y y x)
    (tie_N23_y x y y x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x y y) y x y)
    (tie_N23_x (tri x y y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x y y (tri x x y))
    (tie_N23_y x y y (tri x x y))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri y y (tri x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y (tri x x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_yzzz (tri x x (tri x x y))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx (tri y x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x y z (tri x x y) (tri y x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y (tri y x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x y x (tri x y y) (tri y x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y (tri y x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y x x (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y y y x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_cB_y x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z x x (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y z y y y)))))))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri y x x) x y y)
    (tie_N23_z (tri y x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y x x (tri z y y))
    (tie_N23_x y x x (tri z y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri y x x) x z) y y y)
    (tie_N23_y (tri (tri y x x) x z) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri y x x) x y (tri y y y))
    (tie_N23_z (tri y x x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y x x (tri z y (tri y y y)))
    (tie_N23_x y x x (tri z y (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxzz ~ yxxxz`: the chain `xxxzzyy ~ yxxxzyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxzz_yxxxz :
    R (tri x x (tri x z z))
      (tri y x (tri x x z)) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z z)
    (tie_N23_x x x z z))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) z y y)
    (tie_N23_z (tri x x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z (tri z y y))
    (tie_N23_x x x z (tri z y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxzzyy_yxxxzyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z)
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y x x z)
    (tie_N23_x y x x z))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri y x x) x y y)
    (tie_N23_z (tri y x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y x x (tri z y y))
    (tie_N23_x y x x (tri z y y)))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxzzyy ~ yyxxxyy`: the chain `xxxzzyyyy ~ yyxxxyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxzzyy_yyxxxyy :
    R (tri x x (tri x z (tri z y y)))
      (tri y y (tri x x (tri x y y))) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) z y y)
    (tie_N23_z (tri x x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z (tri z y y))
    (tie_N23_x x x z (tri z y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri x x x) z z) y y y)
    (tie_N23_y (tri (tri x x x) z z) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) z y (tri y y y))
    (tie_N23_z (tri x x x) z y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z (tri z y (tri y y y)))
    (tie_N23_x x x z (tri z y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z x z (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y x z (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x y)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x z y y)
    (tie_N23_y x z y y))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri x z y) y x y)
    (tie_N23_y (tri x z y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x z y (tri y x y))
    (tie_N23_y x z y (tri y x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x y y x)
    (tie_N23_y x y y x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x y y) y x y)
    (tie_N23_x (tri x y y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x y y (tri x x y))
    (tie_N23_y x y y (tri x x y))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri y y (tri x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y (tri x x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_yzzz (tri x x (tri x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z y z (tri z x x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x z z x (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_yzzz x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z y y (tri z z x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_z z z x (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_F_zxxx (tri y y y)))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri y y x) x y y)
    (tie_N23_x (tri y y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y y x (tri x y y))
    (tie_N23_x y y x (tri x y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri y y x) x x) y y y)
    (tie_N23_y (tri (tri y y x) x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri y y x) x y (tri y y y))
    (tie_N23_x (tri y y x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y y x (tri x y (tri y y y)))
    (tie_N23_x y y x (tri x y (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxzz ~ yyxxx`: the chain `xxxzzyy ~ yyxxxyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxzz_yyxxx :
    R (tri x x (tri x z z))
      (tri y y (tri x x x)) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z z)
    (tie_N23_x x x z z))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) z y y)
    (tie_N23_z (tri x x x) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z (tri z y y))
    (tie_N23_x x x z (tri z y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxzzyy_yyxxxyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z)
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y y x x)
    (tie_N23_x y y x x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri y y x) x y y)
    (tie_N23_x (tri y y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y y x (tri x y y))
    (tie_N23_x y y x (tri x y y)))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `yyyxz ~ zxyyy`: the chain `zzyyyxz ~ zzzxyyy`, then the pull-back in front along the doubled `z` -/
theorem t_yyyxz_zxyyy :
    R (tri y y (tri y x z))
      (tri z x (tri y y y)) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri z z y) y x z)
    (tie_N23_y (tri z z y) y x z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y (tri y x z))
    (tie_N23_y z z y (tri y x z)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cB_y z)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y y) y x z)
    (tie_N23_x (tri z y y) y x z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y (tri x x z))
    (tie_N23_y z y y (tri x x z))))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_yyyxxxz_zyyyxxz (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxzz_yxxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z)))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (t_xxxzz_yyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y y y x)
    (tie_N23_y y y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y y y x)
    (tie_N23_y y y y x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri y y y) y x x)
    (tie_N23_x (tri y y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y y y (tri x x x))
    (tie_N23_y y y y (tri x x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_cB_y y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y z y y)
    (tie_N23_y y z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y z y y)
    (tie_N23_y y z y y))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri y z y) y x x)
    (tie_N23_y (tri y z y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y z y (tri y x x))
    (tie_N23_y y z y (tri y x x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y y z (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z y z (tri y y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cB_y z)
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)))))
    (tie_F_yzzz (tri y y y))))))

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z in
/-- `yyyxz ~ zyyyz`: the chain `zzyyyxz ~ zzzyyyz`, then the pull-back in front along the doubled `z` -/
theorem t_yyyxz_zyyyz :
    R (tri y y (tri y x z))
      (tri z y (tri y y z)) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri y y x) z)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x z)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri y y y) z)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y z)))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `z.xyyy ~ z.yyyz` -/
theorem k_F_xyyy :
    R (tri z x (tri y y y))
      (tri z y (tri y y z)) :=
  (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_yyyxz_zxyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))
    (t_yyyxz_zyyyz (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the clause `xyyy.w ~ yyyz.w` in front of every word: its closed tie behind `z`, then the pull-back in front along `zz` -/
theorem tie_F_xyyy (w : Word) :
    R (tri x y (tri y y w)) (tri y y (tri y z w)) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri y y y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y x y y w))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (k_F_xyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) w))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri y y z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y z w))))))

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z in
/-- `z.zyyy ~ z.yyyx` -/
theorem k_F_zyyy :
    R (tri z z (tri y y y))
      (tri z y (tri y y x)) :=
  (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cB_y z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x))))

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z in
/-- the clause `zyyy.w ~ yyyx.w` in front of every word: its closed tie behind `z`, then the pull-back in front along `zz` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri y y y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y w))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (k_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) w))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri y y x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x w))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pmB_y tie_pmF_z in
/-- `xxxxxyy ~ xxzzxxx`: the chain `xxxxxyyyy ~ xxzzxxxyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxxyy_xxzzxxx :
    R (tri x x (tri x x (tri x y y)))
      (tri x x (tri z z (tri x x x))) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x x x) x y y)
    (tie_N23_x (tri x x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri x y y))
    (tie_N23_x x x x (tri x y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri x x x) x x) y y y)
    (tie_N23_y (tri (tri x x x) x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x x x) x y (tri y y y))
    (tie_N23_x (tri x x x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri x y (tri y y y)))
    (tie_N23_x x x x (tri x y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri y y y))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y y)))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x x z) z x x)
    (tie_N23_x (tri x x z) z x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z x x z (tri x x x))
    (tie_N23_z x x z (tri x x x))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri (tri x x z) z x) x y y)
    (tie_N23_x (tri (tri x x z) z x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x x z) z x (tri x y y))
    (tie_N23_x (tri x x z) z x (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z x x z (tri x x (tri x y y)))
    (tie_N23_z x x z (tri x x (tri x y y)))))))))))

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z in
/-- `yyyxxxx ~ zyyyxxx`: the chain `zzyyyxxxx ~ zzzyyyxxx`, then the pull-back in front along the doubled `z` -/
theorem t_yyyxxxx_zyyyxxx :
    R (tri y y (tri y x (tri x x x)))
      (tri z y (tri y y (tri x x x))) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri y y x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x (tri x x x))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri y y y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y (tri x x x))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxxxxy ~ zzzzzzy`: the chain `xxxxxxyyy ~ zzzzzzyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxxxy_zzzzzzy :
    R (tri x x (tri x x (tri x x y)))
      (tri z z (tri z z (tri z z y))) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x x x) x x y)
    (tie_N23_x (tri x x x) x x y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri x x y))
    (tie_N23_x x x x (tri x x y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri x x x) x x) x y y)
    (tie_N23_y (tri (tri x x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x x x) x x (tri y y y))
    (tie_N23_x (tri x x x) x x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri x x (tri y y y)))
    (tie_N23_x x x x (tri x x (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z z)
    (tie_N23_x x x z z))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) z x (tri x x y))
    (tie_N23_z (tri x x x) z x (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z (tri z x (tri x x y)))
    (tie_N23_x x x z (tri z x (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (t_xxxzz_yxxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y x x z)
    (tie_N23_x y x x z))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri y x x) x x (tri x x y))
    (tie_N23_z (tri y x x) x x (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y x x (tri z x (tri x x y)))
    (tie_N23_x y x x (tri z x (tri x x y))))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_F_zxxx y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (t_xxxxxyy_xxzzxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pmB_y tie_pmF_z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x y x (tri x z z) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_z x x z (tri x x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (t_xxxzz_yyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y y y (tri x x x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_x y x x (tri x x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri y y y) x x x)
    (tie_N23_x (tri y y y) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y y x (tri x x x))
    (tie_N23_y y y x (tri x x x))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri (tri y y y) x x) x x x)
    (tie_N23_x (tri (tri y y y) x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri y y y) x x (tri x x x))
    (tie_N23_x (tri y y y) x x (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y y x (tri x x (tri x x x)))
    (tie_N23_y y y x (tri x x (tri x x x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (t_yyyxxxx_zyyyxxx (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y y) y x x)
    (tie_N23_x (tri z y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y (tri x x x))
    (tie_N23_y z y y (tri x x x))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri (tri z y y) y x) x x x)
    (tie_N23_x (tri (tri z y y) y x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y y) y x (tri x x x))
    (tie_N23_x (tri z y y) y x (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y (tri x x (tri x x x)))
    (tie_N23_y z y y (tri x x (tri x x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y y) y x (tri x x x))
    (tie_N23_x (tri z y y) y x (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y (tri x x (tri x x x)))
    (tie_N23_y z y y (tri x x (tri x x x))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri z z y) y x (tri x x x))
    (tie_N23_y (tri z z y) y x (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y (tri y x (tri x x x)))
    (tie_N23_y z z y (tri y x (tri x x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri y y x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x (tri x x x))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri y y y) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y (tri x x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y y) y x x)
    (tie_N23_x (tri z y y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y (tri x x x))
    (tie_N23_y z y y (tri x x x)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri z z y) y x x)
    (tie_N23_y (tri z z y) y x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y (tri y x x))
    (tie_N23_y z z y (tri y x x)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri y y x) x)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri y y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y x)))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cB_y z)
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y))))))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri z z z) z z y)
    (tie_N23_z (tri z z z) z z y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z z z z (tri z z y))
    (tie_N23_z z z z (tri z z y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri z z z) z z) z y y)
    (tie_N23_y (tri (tri z z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri z z z) z z (tri y y y))
    (tie_N23_z (tri z z z) z z (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z z z z (tri z z (tri y y y)))
    (tie_N23_z z z z (tri z z (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxxxxy ~ yzzzzzz`: the chain `xxxxxxyyy ~ yzzzzzzyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxxxy_yzzzzzz :
    R (tri x x (tri x x (tri x x y)))
      (tri y z (tri z z (tri z z z))) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x x x) x x y)
    (tie_N23_x (tri x x x) x x y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri x x y))
    (tie_N23_x x x x (tri x x y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri x x x) x x) x y y)
    (tie_N23_y (tri (tri x x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x x x) x x (tri y y y))
    (tie_N23_x (tri x x x) x x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri x x (tri y y y)))
    (tie_N23_x x x x (tri x x (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z z)
    (tie_N23_x x x z z))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) z x (tri x x y))
    (tie_N23_z (tri x x x) z x (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x z (tri z x (tri x x y)))
    (tie_N23_x x x z (tri z x (tri x x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (t_xxxzz_yxxxz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y x x z)
    (tie_N23_x y x x z))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri y x x) x x (tri x x y))
    (tie_N23_z (tri y x x) x x (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y x x (tri z x (tri x x y)))
    (tie_N23_x y x x (tri z x (tri x x y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_F_zxxx y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x y x (tri x x (tri x x y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x x (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_x x x y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (t_xxxxxxy_zzzzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z y z (tri z z (tri z z y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_z z z y y))))))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri y z z) z z z)
    (tie_N23_z (tri y z z) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z y z z (tri z z z))
    (tie_N23_z y z z (tri z z z))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri (tri y z z) z z) z y y)
    (tie_N23_z (tri (tri y z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri y z z) z z (tri z y y))
    (tie_N23_z (tri y z z) z z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z y z z (tri z z (tri z y y)))
    (tie_N23_z y z z (tri z z (tri z y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `zxzzz ~ zzzzy`: the chain `zzzxzzz ~ zzzzzzy`, then the pull-back in front along the doubled `z` -/
theorem t_zxzzz_zzzzy :
    R (tri z x (tri z z z))
      (tri z z (tri z z y)) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_yzzz (tri z z z)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxxxxy_yzzzzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))
    (t_xxxxxxy_zzzzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `z.xzzz ~ z.zzzy` -/
theorem k_F_xzzz :
    R (tri z x (tri z z z))
      (tri z z (tri z z y)) :=
  (t_zxzzz_zzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the clause `xzzz.w ~ zzzy.w` in front of every word: its closed tie behind `z`, then the pull-back in front along `zz` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri z z z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_z x z z w))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (k_F_xzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) w))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri z z y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_z z z y w))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxxzyy ~ xyxxxyy`: the chain `xxxxzyyyy ~ xyxxxyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxzyy_xyxxxyy :
    R (tri x x (tri x x (tri z y y)))
      (tri x y (tri x x (tri x y y))) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) x y y)
    (tie_N23_z (tri x x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri z y y))
    (tie_N23_x x x x (tri z y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri x x x) x z) y y y)
    (tie_N23_y (tri (tri x x x) x z) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) x y (tri y y y))
    (tie_N23_z (tri x x x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri z y (tri y y y)))
    (tie_N23_x x x x (tri z y (tri y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x z y y)
    (tie_N23_y x z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z x x (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y z y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cB_y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y x y y x)
    (tie_N23_y x y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y x x (tri y y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y y y x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x x (tri x y y) (tri y x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y (tri y x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x z (tri x x y) (tri y x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y (tri y x y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri y x y))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x x y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z x z (tri z x x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x z z x (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_yzzz x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z x y (tri z z x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_z z z x (tri x x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_F_zxxx (tri y y y))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x y x) x y y)
    (tie_N23_x (tri x y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x y x (tri x y y))
    (tie_N23_x x y x (tri x y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri x y x) x x) y y y)
    (tie_N23_y (tri (tri x y x) x x) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x y x) x y (tri y y y))
    (tie_N23_x (tri x y x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x y x (tri x y (tri y y y)))
    (tie_N23_x x y x (tri x y (tri y y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxxxxz ~ zzzzzzz`: the chain `xxxxxxzyy ~ zzzzzzzyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxxxz_zzzzzzz :
    R (tri x x (tri x x (tri x x z)))
      (tri z z (tri z z (tri z z z))) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x x x) x x z)
    (tie_N23_x (tri x x x) x x z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri x x z))
    (tie_N23_x x x x (tri x x z))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri (tri x x x) x x) x y y)
    (tie_N23_z (tri (tri x x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x x x) x x (tri z y y))
    (tie_N23_x (tri x x x) x x (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri x x (tri z y y)))
    (tie_N23_x x x x (tri x x (tri z y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (t_xxxxzyy_xyxxxyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri x x (tri x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x x (tri x x y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x x (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_x x x y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (t_xxxxxxy_zzzzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri z z (tri z z y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_z z z y y)))))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri z z z) z z z)
    (tie_N23_z (tri z z z) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z z z z (tri z z z))
    (tie_N23_z z z z (tri z z z))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri (tri z z z) z z) z y y)
    (tie_N23_z (tri (tri z z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri z z z) z z (tri z y y))
    (tie_N23_z (tri z z z) z z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z z z z (tri z z (tri z y y)))
    (tie_N23_z z z z (tri z z (tri z y y)))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxxz ~ xyxxx`: the chain `xxxxzyy ~ xyxxxyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxxz_xyxxx :
    R (tri x x (tri x x z))
      (tri x y (tri x x x)) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x z)
    (tie_N23_x x x x z))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri x x x) x y y)
    (tie_N23_z (tri x x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x x (tri z y y))
    (tie_N23_x x x x (tri z y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxxzyy_xyxxxyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z)
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x y x x)
    (tie_N23_x x y x x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri x y x) x y y)
    (tie_N23_x (tri x y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x y x (tri x y y))
    (tie_N23_x x y x (tri x y y)))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `z.z^6 ~ z.x^6` -/
theorem k_sqF_z_x :
    R (tri z z (tri z z (tri z z z)))
      (tri z x (tri x x (tri x x x))) :=
  (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxxxxz_zzzzzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (t_xxxxz_xyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri x x x)))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the square in front of every word, `z^6.w ~ x^6.w`: `z.z^6 ~ z.x^6` behind `z`, then the pull-back in front along `zz` -/
theorem sqF_z_x (w : Word) :
    R (tri z z (tri z z (tri z z w)))
      (tri x x (tri x x (tri x x w))) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri z z (tri z z z)) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri z z z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_z z z z w))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (k_sqF_z_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) w))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x (tri x x x)) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x x (tri x x x) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_x x x x w))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the pull-back in front along `xx`: `xx.u ~ xx.v` behind `x^4`, the square at `u` and at `v`, then the pull-back in front along `zz` three times -/
theorem tie_pbF_x {u v : Word} (h1 : R (tri x x u) (tri x x v)) :
    R u v :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (sqF_z_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z u)
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) h1))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (sqF_z_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z v)))))))

include tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxyyyx ~ yxxxyyy`: the chain `xxxyyyxyy ~ yxxxyyyyy`, then the pull-back behind along the doubled `y` -/
theorem t_xxxyyyx_yxxxyyy :
    R (tri x x (tri x y (tri y y x)))
      (tri y x (tri x x (tri y y y))) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri x x x) y y x)
    (tie_N23_y (tri x x x) y y x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x y (tri y y x))
    (tie_N23_x x x y (tri y y x))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri (tri x x x) y y) y y y)
    (tie_N23_x (tri (tri x x x) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri x x x) y y (tri x y y))
    (tie_N23_y (tri x x x) y y (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x x x y (tri y y (tri x y y)))
    (tie_N23_x x x y (tri y y (tri x y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri y y (tri x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y y) (tri x y y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y (tri x y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x y) (tri x y y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y (tri x y y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri x y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_yzzz (tri x x (tri x y y))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x y z (tri x x y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y (tri y y y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x y x (tri x y y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y (tri y y y)))))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri y x x) x y y)
    (tie_N23_y (tri y x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y x x (tri y y y))
    (tie_N23_x y x x (tri y y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri y x x) x y) y y y)
    (tie_N23_y (tri (tri y x x) x y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri y x x) x y (tri y y y))
    (tie_N23_y (tri y x x) x y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x y x x (tri y y (tri y y y)))
    (tie_N23_x y x x (tri y y (tri y y y)))))))))))

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z in
/-- `yyyxxxy ~ zyyyxxy`: the chain `zzyyyxxxy ~ zzzyyyxxy`, then the pull-back in front along the doubled `z` -/
theorem t_yyyxxxy_zyyyxxy :
    R (tri y y (tri y x (tri x x y)))
      (tri z y (tri y y (tri x x y))) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri y y x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x (tri x x y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri y y y) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y (tri x x y))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxxxxz ~ yyyxyyy`: the chain `zzxxxxxxz ~ zzyyyxyyy`, then the pull-back in front along the doubled `z` -/
theorem t_xxxxxxz_yyyxyyy :
    R (tri x x (tri x x (tri x x z)))
      (tri y y (tri y x (tri y y y))) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (t_xxxxz_xyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z)))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_zxxx (tri x x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_yzzz (tri x x (tri x x x))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z y z (tri z x x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x z z x (tri x x x)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_F_yzzz x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x x)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z y y (tri z z x) (tri x x x))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_z z z x (tri x x x))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx x))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x y x))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y y) x)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x y x))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_F_zxxx (tri y y x))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (t_xxxyyyx_yxxxyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_pmB_y tie_pmF_z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri y y y) x x y)
    (tie_N23_x (tri y y y) x x y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y y x (tri x x y))
    (tie_N23_y y y x (tri x x y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri y y y) x x) x y y)
    (tie_N23_y (tri (tri y y y) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri y y y) x x (tri y y y))
    (tie_N23_x (tri y y y) x x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y y y x (tri x x (tri y y y)))
    (tie_N23_y y y x (tri x x (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (t_yyyxxxy_zyyyxxy (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y y) y x y)
    (tie_N23_x (tri z y y) y x y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y (tri x x y))
    (tie_N23_y z y y (tri x x y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri z y y) y x) x y y)
    (tie_N23_y (tri (tri z y y) y x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y y) y x (tri y y y))
    (tie_N23_x (tri z y y) y x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y (tri x x (tri y y y)))
    (tie_N23_y z y y (tri x x (tri y y y)))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y y) y x (tri y y y))
    (tie_N23_x (tri z y y) y x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y (tri x x (tri y y y)))
    (tie_N23_y z y y (tri x x (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri z z y) y x (tri y y y))
    (tie_N23_y (tri z z y) y x (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y (tri y x (tri y y y)))
    (tie_N23_y z z y (tri y x (tri y y y))))))))))))))

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z in
/-- `yyyxyyy ~ zyyyyyy`: the chain `zzyyyxyyy ~ zzzyyyyyy`, then the pull-back in front along the doubled `z` -/
theorem t_yyyxyyy_zyyyyyy :
    R (tri y y (tri y x (tri y y y)))
      (tri z y (tri y y (tri y y y))) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri y y x) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y y y x (tri y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri y y y) (tri y y y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_y z y y (tri y y y))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `z.z^6 ~ z.y^6` -/
theorem k_sqF_z_y :
    R (tri z z (tri z z (tri z z z)))
      (tri z y (tri y y (tri y y y))) :=
  (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxxxxz_zzzzzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxxxxz_yyyxyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z)
    (t_yyyxyyy_zyyyyyy (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z)))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the square in front of every word, `z^6.w ~ y^6.w`: `z.z^6 ~ z.y^6` behind `z`, then the pull-back in front along `zz` -/
theorem sqF_z_y (w : Word) :
    R (tri z z (tri z z (tri z z w)))
      (tri y y (tri y y (tri y y w))) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri z z (tri z z z)) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri z z z) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_z z z z w))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (k_sqF_z_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) w))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z z (tri y y (tri y y y)) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y y y (tri y y y) w)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_y y y y w))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the pull-back in front along `yy`: `yy.u ~ yy.v` behind `y^4`, the square at `u` and at `v`, then the pull-back in front along `zz` three times -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (sqF_z_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z u)
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) h1))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (sqF_z_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z v)))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `xxxxxxy ~ yyyyyyy`: the chain `zzxxxxxxy ~ zzyyyyyyy`, then the pull-back in front along the doubled `z` -/
theorem t_xxxxxxy_yyyyyyy :
    R (tri x x (tri x x (tri x x y)))
      (tri y y (tri y y (tri y y y))) :=
  (tie_pbF_z (R := R) tie_N23_z tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z z (tri x x x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_x x x x (tri x x y)))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_F_zxxx x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri x x y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x y x) (tri x x y))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_y x x x (tri x x y))))))
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y x x (tri x x x) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_x y x x y))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxxz_xyxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x x (tri x x z) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_x x x z y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x z x (tri x x (tri x x z)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x x (tri x x z) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_x x x z y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (t_xxxxxxz_yyyxyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y z y (tri y x (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_y x y y y)))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y x)
    (tie_N23_y z y y x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri z y y) y y (tri y y y))
    (tie_N23_x (tri z y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z y y (tri x y (tri y y y)))
    (tie_N23_y z y y (tri x y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_cB_y z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y y)
    (tie_N23_y z z y y))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri z z y) y y (tri y y y))
    (tie_N23_y (tri z z y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y z z y (tri y y (tri y y y)))
    (tie_N23_y z z y (tri y y (tri y y y))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `y^6.y ~ x^6.y` -/
theorem k_sqB_y_x :
    R (tri y y (tri y y (tri y y y)))
      (tri x x (tri x x (tri x x y))) :=
  (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxxxxy_yyyyyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the square behind every word, `w.y^6 ~ w.x^6`: `y^6.y ~ x^6.y` in front of `y`, then the pull-back behind along `yy` -/
theorem sqB_y_x (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w x x) x x) x x) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y w y y y)
    (tie_N23_y w y y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y w y y y)
    (tie_N23_y w y y y))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y)))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri w y y) y y) y y y)
    (tie_N23_y (tri (tri w y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri w y y) y y (tri y y y))
    (tie_N23_y (tri w y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y w y y (tri y y (tri y y y)))
    (tie_N23_y w y y (tri y y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y w y (tri y y (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) w) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_y y y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) w) (k_sqB_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x w x (tri x x (tri x x y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) w) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_x x x (tri x x y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) (tie_N23_x x x y y)))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x w x x x)
    (tie_N23_x w x x x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x w x x x)
    (tie_N23_x w x x x))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri w x x) x x x)
    (tie_N23_x (tri w x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x w x x (tri x x x))
    (tie_N23_x w x x (tri x x x)))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri w x x) x x x)
    (tie_N23_x (tri w x x) x x x))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x w x x (tri x x x))
    (tie_N23_x w x x (tri x x x))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri (tri w x x) x x) x y y)
    (tie_N23_x (tri (tri w x x) x x) x y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x (tri w x x) x x (tri x y y))
    (tie_N23_x (tri w x x) x x (tri x y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_x w x x (tri x x (tri x y y)))
    (tie_N23_x w x x (tri x x (tri x y y))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the pull-back behind along `xx`: `u.xx ~ v.xx` in front of `x^4`, the square at `u` and at `v`, then the pull-back behind along `yy` three times -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (sqB_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z u)
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_cong h1 ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x) ((tie_refl (R := R) tie_N23_z tie_pmF_z) x))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (sqB_y_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z v)))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- `y^6.y ~ z^6.y` -/
theorem k_sqB_y_z :
    R (tri y y (tri y y (tri y y y)))
      (tri z z (tri z z (tri z z y))) :=
  (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (t_xxxxxxy_yyyyyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))
    (t_xxxxxxy_zzzzzzy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the square behind every word, `w.y^6 ~ w.z^6`: `y^6.y ~ z^6.y` in front of `y`, then the pull-back behind along `yy` -/
theorem sqB_y_z (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w z z) z z) z z) :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y w y y y)
    (tie_N23_y w y y y)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y w y y y)
    (tie_N23_y w y y y))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y)))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri w y y) y y y)
    (tie_N23_y (tri w y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y w y y (tri y y y))
    (tie_N23_y w y y (tri y y y))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri (tri w y y) y y) y y y)
    (tie_N23_y (tri (tri w y y) y y) y y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y (tri w y y) y y (tri y y y))
    (tie_N23_y (tri w y y) y y (tri y y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_y w y y (tri y y (tri y y y)))
    (tie_N23_y w y y (tri y y (tri y y y))))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y w y (tri y y (tri y y y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) w) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_y y y (tri y y y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) (tie_N23_y y y y y))))))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) w) (k_sqB_y_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z w z (tri z z (tri z z y)) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) w) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N23_z z z (tri z z y) y)
    (tie_cong ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) (tie_N23_z z z y y)))))))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z w z z z)
    (tie_N23_z w z z z)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z w z z z)
    (tie_N23_z w z z z))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri w z z) z z z)
    (tie_N23_z (tri w z z) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z w z z (tri z z z))
    (tie_N23_z w z z (tri z z z)))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri w z z) z z z)
    (tie_N23_z (tri w z z) z z z))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z w z z (tri z z z))
    (tie_N23_z w z z (tri z z z))))) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y) ((tie_refl (R := R) tie_N23_z tie_pmF_z) y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri (tri w z z) z z) z y y)
    (tie_N23_z (tri (tri w z z) z z) z y y))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z (tri w z z) z z (tri z y y))
    (tie_N23_z (tri w z z) z z (tri z y y)))
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_N12_z w z z (tri z z (tri z y y)))
    (tie_N23_z w z z (tri z z (tri z y y))))))))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z in
/-- the pull-back behind along `zz`: `u.zz ~ v.zz` in front of `z^4`, the square at `u` and at `v`, then the pull-back behind along `yy` three times -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (sqB_y_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z u)
    (tie_trans (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (tie_cong (tie_cong h1 ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z)) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z) ((tie_refl (R := R) tie_N23_z tie_pmF_z) z))
    (tie_back (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) (sqB_y_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y tie_pmF_z v)))))))

end

end Row3_z

/-! ## Nine

Assumed: the centre (+1), the congruence and the pull-back with the meet in front along `xx` and behind along
`yy`; and the load triplet at three frames, the nesting at the frame's letter (the law's two lines) and the cube
clause `c.aaa.w ~ aaa.b.w` at the frame `a b c`, in front of every word, at `x y z` (`z.xxx ~ xxx.y`), `y x z`
(`z.yyy ~ yyy.x`) and `z x y` (`y.zzz ~ zzz.x`). Twelve, every one written in front. Recovered: the clause behind of `Row3_x`'s frame 1,
`w.yyy.x ~ w.z.yyy` (`cB_y`: a doubled `y` behind both sides, the nesting at the letters, the front clause at `y`,
the pull-back behind along `yy`), then, through `Row3_x`, as the law writes them, the law's eleven rules that
are not assumed: the twelve carry the twenty-one. The clause read backwards is the clause with the frame's two
dual loads exchanged, so the second frame, `y z x` read backwards in `Row3_x`, is written here in front as `y x z`.
-/

namespace Nine

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pmF_x : ∀ {s u v : Word}, R s (tri x x u) → R s (tri x x v) → R u v)
  (tie_pmB_y : ∀ {s u v : Word}, R s (tri u y y) → R s (tri v y y) → R u v)

include tie_N23_x tie_pmF_x in
/-- reflexivity, as in `Row3_x` -/
theorem tie_refl (w : Word) :
    R w w :=
  (Row3_x.tie_refl (R := R) tie_N23_x tie_pmF_x w)

include tie_cong tie_N23_x tie_pmF_x in
/-- the meet, as in `Row3_x` -/
theorem tie_meet {s a c : Word} (h1 : R s a) (h2 : R s c) :
    R a c :=
  (Row3_x.tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x h1 h2)

include tie_N23_x tie_pmF_x tie_pmB_y in
/-- the pull-back behind along `yy`, as in `Row3_x` -/
theorem tie_pbB_y {u v : Word} (h1 : R (tri u y y) (tri v y y)) :
    R u v :=
  (Row3_x.tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y in
/-- the clause of `Row3_x`'s frame 1, behind every word, `w.yyy.x ~ w.z.yyy`: `yy` put behind both sides of `w.z.yyy ~ w.yyy.x`, the nestings at `y` and `x`, the front clause at `y` in the middle, then the pull-back behind along `yy` -/
theorem cB_y (w : Word) :
    R (tri (tri w y y) y x) (tri (tri w z y) y y) :=
  (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri w z y) y y y) (tie_N12_y w z (tri y y y) y)) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) w) (tie_F_zyyy y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y)) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri w y y) y y y) (tie_N12_y w y (tri y x y) y)))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (Row3_x.tie_F_yxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_F_xyyy (w : Word) :
    R (tri x y (tri y y w)) (tri y y (tri y z w)) :=
  (Row3_x.tie_F_xyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  (Row3_x.tie_F_xzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_N23_x tie_pmF_x in
/-- `Row3_x`'s theorem -/
theorem tie_pbF_x {u v : Word} (h1 : R (tri x x u) (tri x x v)) :
    R u v :=
  (Row3_x.tie_pbF_x (R := R) tie_N23_x tie_pmF_x h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (Row3_x.tie_pbF_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (Row3_x.tie_pbF_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (Row3_x.tie_pbB_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (Row3_x.tie_pbB_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

end

end Nine

/-! ## Step6

No relation but `R`: a frame is a side and three words `(a; b, c)`, and a frame of `R` is one at which `R`
holds the load triplet, the nesting at `a` (the law's two lines) and the clause in front of every word,
`c.aaa ~ aaa.b` in front and `b.aaa ~ aaa.c` behind. The map takes `(a; b, c)` on one side to `(b; c, a)` on the
other; from `(x; y, z)` in front its frames are 0 to 5, and 6 is 0. Block `k`: the centre, the congruence and a
pull-back with the meet in front and one behind, and the frames `k`, `k+1`, `k+2`; block 0 is `Nine`'s twelve.
Recovered: block `k` gives the clause of frame `k+3` (`next_k`), whose nestings are those of frame `k`, and the
pull-backs of block `k+1` that it does not hold (`centreF_k`, `centreB_k`). So three frames in a row with the
centre give the fourth, the centre carried one step, and six steps return to block 0. Each theorem is one of
`Nine`'s at a naming of the letters: an instance, no new chain. The variables name each block's rules among the
law's nestings and clauses and the pull-backs with the meet at every letter; a theorem includes its block's.
-/

namespace Step6

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
  (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
  (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pmF_x : ∀ {s u v : Word}, R s (tri x x u) → R s (tri x x v) → R u v)
  (tie_pmF_y : ∀ {s u v : Word}, R s (tri y y u) → R s (tri y y v) → R u v)
  (tie_pmF_z : ∀ {s u v : Word}, R s (tri z z u) → R s (tri z z v) → R u v)
  (tie_pmB_x : ∀ {s u v : Word}, R s (tri u x x) → R s (tri v x x) → R u v)
  (tie_pmB_y : ∀ {s u v : Word}, R s (tri u y y) → R s (tri v y y) → R u v)
  (tie_pmB_z : ∀ {s u v : Word}, R s (tri u z z) → R s (tri v z z) → R u v)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- frames 0, 1, 2: the clause of frame 3, `y.xxx ~ xxx.z`, `Nine`'s own -/
theorem next_0 (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (Nine.tie_F_yxxx (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- frames 0, 1, 2: the pull-back with the meet behind along `zz` of block 1's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_0 {s u v : Word} (h1 : R s (tri u z z)) (h2 : R s (tri v z z)) :
    R u v :=
  (Nine.tie_pbB_z (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y (Nine.tie_meet (x := x) (R := R) tie_cong tie_N23_x tie_pmF_x h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_z in
/-- frames 1, 2, 3: the clause of frame 4, `x.yyy ~ yyy.z`, `Nine`'s at the naming `x` as `x`, `y` as `z`, `z` as `y` -/
theorem next_1 (w : Word) :
    R (tri x y (tri y y w)) (tri y y (tri y z w)) :=
  (Nine.tie_F_xzzz (x := x) (y := z) (z := y) (R := R) tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_zyyy tie_pmF_x tie_pmB_z w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_z in
/-- frames 1, 2, 3: the pull-back with the meet in front along `zz` of block 2's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreF_1 {s u v : Word} (h1 : R s (tri z z u)) (h2 : R s (tri z z v)) :
    R u v :=
  (Nine.tie_pbF_y (x := x) (y := z) (z := y) (R := R) tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_zyyy tie_pmF_x tie_pmB_z (Nine.tie_meet (x := x) (R := R) tie_cong tie_N23_x tie_pmF_x h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_z in
/-- frames 1, 2, 3: the pull-back with the meet behind along `xx` of block 2's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_1 {s u v : Word} (h1 : R s (tri u x x)) (h2 : R s (tri v x x)) :
    R u v :=
  (Nine.tie_pbB_x (x := x) (y := z) (z := y) (R := R) tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_zyyy tie_pmF_x tie_pmB_z (Nine.tie_meet (x := x) (R := R) tie_cong tie_N23_x tie_pmF_x h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pmF_z tie_pmB_x in
/-- frames 2, 3, 4: the clause of frame 5, `x.zzz ~ zzz.y`, `Nine`'s at the naming `x` as `z`, `y` as `x`, `z` as `y` -/
theorem next_2 (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  (Nine.tie_F_yxxx (x := z) (y := x) (z := y) (R := R) tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_yzzz tie_F_yxxx tie_F_xyyy tie_pmF_z tie_pmB_x w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pmF_z tie_pmB_x in
/-- frames 2, 3, 4: the pull-back with the meet behind along `yy` of block 3's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_2 {s u v : Word} (h1 : R s (tri u y y)) (h2 : R s (tri v y y)) :
    R u v :=
  (Nine.tie_pbB_z (x := z) (y := x) (z := y) (R := R) tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_yzzz tie_F_yxxx tie_F_xyyy tie_pmF_z tie_pmB_x (Nine.tie_meet (x := z) (R := R) tie_cong tie_N23_z tie_pmF_z h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pmF_z tie_pmB_y in
/-- frames 3, 4, 5: the clause of frame 0, `z.xxx ~ xxx.y`, `Nine`'s at the naming `x` as `z`, `y` as `y`, `z` as `x` -/
theorem next_3 (w : Word) :
    R (tri z x (tri x x w)) (tri x x (tri x y w)) :=
  (Nine.tie_F_xzzz (x := z) (y := y) (z := x) (R := R) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_yxxx tie_pmF_z tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pmF_z tie_pmB_y in
/-- frames 3, 4, 5: the pull-back with the meet in front along `yy` of block 4's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreF_3 {s u v : Word} (h1 : R s (tri y y u)) (h2 : R s (tri y y v)) :
    R u v :=
  (Nine.tie_pbF_y (x := z) (y := y) (z := x) (R := R) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_yxxx tie_pmF_z tie_pmB_y (Nine.tie_meet (x := z) (R := R) tie_cong tie_N23_z tie_pmF_z h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pmF_z tie_pmB_y in
/-- frames 3, 4, 5: the pull-back with the meet behind along `zz` of block 4's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_3 {s u v : Word} (h1 : R s (tri u z z)) (h2 : R s (tri v z z)) :
    R u v :=
  (Nine.tie_pbB_x (x := z) (y := y) (z := x) (R := R) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_yxxx tie_pmF_z tie_pmB_y (Nine.tie_meet (x := z) (R := R) tie_cong tie_N23_z tie_pmF_z h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pmF_y tie_pmB_z in
/-- frames 4, 5, 0: the clause of frame 1, `z.yyy ~ yyy.x`, `Nine`'s at the naming `x` as `y`, `y` as `z`, `z` as `x` -/
theorem next_4 (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  (Nine.tie_F_yxxx (x := y) (y := z) (z := x) (R := R) tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_xyyy tie_F_xzzz tie_F_zxxx tie_pmF_y tie_pmB_z w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pmF_y tie_pmB_z in
/-- frames 4, 5, 0: the pull-back with the meet behind along `xx` of block 5's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_4 {s u v : Word} (h1 : R s (tri u x x)) (h2 : R s (tri v x x)) :
    R u v :=
  (Nine.tie_pbB_z (x := y) (y := z) (z := x) (R := R) tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_xyyy tie_F_xzzz tie_F_zxxx tie_pmF_y tie_pmB_z (Nine.tie_meet (x := y) (R := R) tie_cong tie_N23_y tie_pmF_y h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pmF_y tie_pmB_x in
/-- frames 5, 0, 1: the clause of frame 2, `y.zzz ~ zzz.x`, `Nine`'s at the naming `x` as `y`, `y` as `x`, `z` as `z` -/
theorem next_5 (w : Word) :
    R (tri y z (tri z z w)) (tri z z (tri z x w)) :=
  (Nine.tie_F_xzzz (x := y) (y := x) (z := z) (R := R) tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_xzzz tie_pmF_y tie_pmB_x w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pmF_y tie_pmB_x in
/-- frames 5, 0, 1: the pull-back with the meet in front along `xx` of block 0's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreF_5 {s u v : Word} (h1 : R s (tri x x u)) (h2 : R s (tri x x v)) :
    R u v :=
  (Nine.tie_pbF_y (x := y) (y := x) (z := z) (R := R) tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_xzzz tie_pmF_y tie_pmB_x (Nine.tie_meet (x := y) (R := R) tie_cong tie_N23_y tie_pmF_y h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pmF_y tie_pmB_x in
/-- frames 5, 0, 1: the pull-back with the meet behind along `yy` of block 0's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_5 {s u v : Word} (h1 : R s (tri u y y)) (h2 : R s (tri v y y)) :
    R u v :=
  (Nine.tie_pbB_x (x := y) (y := x) (z := z) (R := R) tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_xzzz tie_pmF_y tie_pmB_x (Nine.tie_meet (x := y) (R := R) tie_cong tie_N23_y tie_pmF_y h1 h2))

end

end Step6

/-! ## Instances

Assumed: the law's twenty-one. Recovered: each instance of the triplet at the turn's three frames that is
no rule of the law. The pull-back with the meet in front and behind at each letter (`pmF_c`, `pmB_c`), and the
cube clause of each frame read backwards, behind every word (`cB_a`); the nestings and the clauses in front at
the frames are the law's own rules; the nesting read backwards (`n12r_c`), the nesting at the frames read backwards,
by the symmetry.
-/

namespace Instances

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
  (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
  (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
  (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
  (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)

include tie_meet tie_pbF_x in
/-- the pull-back with the meet in front along `xx` -/
theorem pmF_x {s u v : Word} (h1 : R s (tri x x u)) (h2 : R s (tri x x v)) :
    R u v :=
  (tie_pbF_x (tie_meet h1 h2))

include tie_meet tie_pbB_x in
/-- the pull-back with the meet behind along `xx` -/
theorem pmB_x {s u v : Word} (h1 : R s (tri u x x)) (h2 : R s (tri v x x)) :
    R u v :=
  (tie_pbB_x (tie_meet h1 h2))

include tie_meet tie_pbF_y in
/-- the pull-back with the meet in front along `yy` -/
theorem pmF_y {s u v : Word} (h1 : R s (tri y y u)) (h2 : R s (tri y y v)) :
    R u v :=
  (tie_pbF_y (tie_meet h1 h2))

include tie_meet tie_pbB_y in
/-- the pull-back with the meet behind along `yy` -/
theorem pmB_y {s u v : Word} (h1 : R s (tri u y y)) (h2 : R s (tri v y y)) :
    R u v :=
  (tie_pbB_y (tie_meet h1 h2))

include tie_meet tie_pbF_z in
/-- the pull-back with the meet in front along `zz` -/
theorem pmF_z {s u v : Word} (h1 : R s (tri z z u)) (h2 : R s (tri z z v)) :
    R u v :=
  (tie_pbF_z (tie_meet h1 h2))

include tie_meet tie_pbB_z in
/-- the pull-back with the meet behind along `zz` -/
theorem pmB_z {s u v : Word} (h1 : R s (tri u z z)) (h2 : R s (tri v z z)) :
    R u v :=
  (tie_pbB_z (tie_meet h1 h2))

include tie_refl tie_meet tie_N12_x in
/-- the nesting at `x` read backwards, as the map's frames read backwards write it -/
theorem n12r_x (a b d e : Word) :
    R (tri a (tri b x d) e) (tri (tri a b x) d e) :=
  (tie_back tie_refl tie_meet (tie_N12_x a b d e))

include tie_refl tie_meet tie_N12_y in
/-- the nesting at `y` read backwards, as the map's frames read backwards write it -/
theorem n12r_y (a b d e : Word) :
    R (tri a (tri b y d) e) (tri (tri a b y) d e) :=
  (tie_back tie_refl tie_meet (tie_N12_y a b d e))

include tie_refl tie_meet tie_N12_z in
/-- the nesting at `z` read backwards, as the map's frames read backwards write it -/
theorem n12r_z (a b d e : Word) :
    R (tri a (tri b z d) e) (tri (tri a b z) d e) :=
  (tie_back tie_refl tie_meet (tie_N12_z a b d e))

include tie_refl tie_meet tie_F_yxxx in
/-- `xxxz.y ~ yxxx.y` -/
theorem k_cB_x :
    R (tri x x (tri x z y))
      (tri y x (tri x x y)) :=
  (tie_back tie_refl tie_meet (tie_F_yxxx y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_y in
/-- the clause at the turn's frame at `x` read backwards, behind every word: `xxxz.y ~ yxxx.y` in front of `y`, then the pull-back behind along `yy` -/
theorem cB_x (w : Word) :
    R (tri (tri w x x) x z) (tri (tri w y x) x x) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_x w x x z)
    (tie_N23_x w x x z)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x w x x z)
    (tie_N23_x w x x z))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri w x x) x y y)
    (tie_N23_z (tri w x x) x y y))
    (tie_trans tie_refl tie_meet (tie_N12_x w x x (tri z y y))
    (tie_N23_x w x x (tri z y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x w x (tri x z y) y)
    (tie_cong (tie_refl w) (tie_refl x) (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl w) (k_cB_x (R := R) tie_refl tie_meet tie_F_yxxx) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x w y (tri x x y) y)
    (tie_cong (tie_refl w) (tie_refl y) (tie_N23_x x x y y)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_x w y x x)
    (tie_N23_x w y x x)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x w y x x)
    (tie_N23_x w y x x))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri w y x) x y y)
    (tie_N23_x (tri w y x) x y y))
    (tie_trans tie_refl tie_meet (tie_N12_x w y x (tri x y y))
    (tie_N23_x w y x (tri x y y))))))))))

include tie_refl tie_meet tie_F_zyyy in
/-- `yyyx.y ~ zyyy.y` -/
theorem k_cB_y :
    R (tri y y (tri y x y))
      (tri z y (tri y y y)) :=
  (tie_back tie_refl tie_meet (tie_F_zyyy y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_y in
/-- the clause at the turn's frame at `y` read backwards, behind every word: `yyyx.y ~ zyyy.y` in front of `y`, then the pull-back behind along `yy` -/
theorem cB_y (w : Word) :
    R (tri (tri w y y) y x) (tri (tri w z y) y y) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_y w y y x)
    (tie_N23_y w y y x)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y w y y x)
    (tie_N23_y w y y x))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri w y y) y y y)
    (tie_N23_x (tri w y y) y y y))
    (tie_trans tie_refl tie_meet (tie_N12_y w y y (tri x y y))
    (tie_N23_y w y y (tri x y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y w y (tri y x y) y)
    (tie_cong (tie_refl w) (tie_refl y) (tie_N23_x y y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl w) (k_cB_y (R := R) tie_refl tie_meet tie_F_zyyy) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y w z (tri y y y) y)
    (tie_cong (tie_refl w) (tie_refl z) (tie_N23_y y y y y)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_y w z y y)
    (tie_N23_y w z y y)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y w z y y)
    (tie_N23_y w z y y))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri w z y) y y y)
    (tie_N23_y (tri w z y) y y y))
    (tie_trans tie_refl tie_meet (tie_N12_y w z y (tri y y y))
    (tie_N23_y w z y (tri y y y))))))))))

include tie_refl tie_meet tie_F_xzzz in
/-- `zzzy.y ~ xzzz.y` -/
theorem k_cB_z :
    R (tri z z (tri z y y))
      (tri x z (tri z z y)) :=
  (tie_back tie_refl tie_meet (tie_F_xzzz y))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_y in
/-- the clause at the turn's frame at `z` read backwards, behind every word: `zzzy.y ~ xzzz.y` in front of `y`, then the pull-back behind along `yy` -/
theorem cB_z (w : Word) :
    R (tri (tri w z z) z y) (tri (tri w x z) z z) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_z w z z y)
    (tie_N23_z w z z y)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z w z z y)
    (tie_N23_z w z z y))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri w z z) z y y)
    (tie_N23_y (tri w z z) z y y))
    (tie_trans tie_refl tie_meet (tie_N12_z w z z (tri y y y))
    (tie_N23_z w z z (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z w z (tri z y y) y)
    (tie_cong (tie_refl w) (tie_refl z) (tie_N23_y z z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl w) (k_cB_z (R := R) tie_refl tie_meet tie_F_xzzz) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z w x (tri z z y) y)
    (tie_cong (tie_refl w) (tie_refl x) (tie_N23_z z z y y)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_z w x z z)
    (tie_N23_z w x z z)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z w x z z)
    (tie_N23_z w x z z))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri w x z) z y y)
    (tie_N23_z (tri w x z) z y y))
    (tie_trans tie_refl tie_meet (tie_N12_z w x z (tri z y y))
    (tie_N23_z w x z (tri z y y))))))))))

end

end Instances

end Tristar3.OneThree
