module

prelude
public import Read3

/-!
# The rungs: loads followed by steps of the centre, the three squares, the three cycles

Over `Centre3`, `Turn3`, `Norm3` and `Read3`; every place of the act read alike. `rs x z w` is `[w x z]`, a step of the
centre behind `w`, and `ls x z w` is `[x z w]`, a step in front. `PTie` is the positive tie with one class of three
pairs on each side, at any twelve words; `StarTie x y z` is `PTie` at the pairs `(x, z)`, `(y, x)`, `(z, y)` in front
and behind.

**What is proved here**, in the tie of the TriStar alone (no step read back) but for the last point.
- `rung1`: the loads followed by one step carry the tie whose pairs are `(rs x, ls y)`, `(rs y, ls z)`, `(rs z, ls x)`
  in front and `(ls y, rs x)`, `(ls z, rs y)`, `(ls x, rs z)` behind (`half_l*`, `half_r*`): each pair is a load
  followed by a step, then a step followed by a load, and its centre is three steps of the centre (the lap).
- `rung2`: the loads followed by two steps carry the tie whose pairs are `(rs^2 y, ls^2 y)`, `(rs^2 x, ls^2 x)`,
  `(rs^2 z, ls^2 z)` in front and `(ls^2 x, rs^2 z)`, `(ls^2 z, rs^2 y)`, `(ls^2 y, rs^2 x)` behind (`turn_l*`,
  `turn_r*`).
- `lap_shift`: whatever tie of pairs written words carry, the same words with three steps behind the first of each
  pair and three in front of the second carry it too. `rung3`: the loads with three steps carry the tie of the TriStar.
- `pure1`, `pure2`, `pure3`: the three squares `zz`, `yy`, `xx`, taken in that order from any of the three, are three
  steps of the centre in front.
- `Cyc`, `Cyc.rot`, `cyc_all`, `cyc_steps`, `cyc_lap`: every written word `w` has its two turns `w1`, `w2`, and the
  turn of `w2` is `w`; a step in front of each is a step behind the next, `[x z w] ~ [w1 x z]`, `[x z w1] ~ [w2 x z]`,
  `[x z w2] ~ [w x z]`; so three steps in front of `w` are three behind it.
- `LapTie` is the tie of the TriStar with one more rule, its lap read back: `[x z [x z [x z u]]] ~ [x z [x z [x z u']]]`
  gives `u ~ u'`. Its rules are not closed under the mirror: the lap is read back in front only. `lap_front`,
  `lap_behind`: it reads back the step in front, and the step behind at written words.
  `meet_read`: it reads back `[X Y u] ~ [X Y u']` at `X = [x x z]`, `Y = [x z y]`, the first pair of `rung1`.
  `laptie_rtie`: it is inside the tie of `Read3` whose two steps are read back.

The tie a rung carries is a tie of pairs, a step behind one word and a step in front of the next. `lap_shift` needs
the middle words of its pairs written, in the form its proof uses; asked of their mirrors, it would need the
letters apart.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Centre

open Word

/-- a step of the centre behind a word -/
noncomputable def rs (x z w : Word) : Word := tri w x z

/-- a step of the centre in front of a word -/
noncomputable def ls (x z w : Word) : Word := tri x z w

/-! ## The tie with one class of pairs on each side -/

/-- the positive tie with the pairs `(a1, b1)`, `(a2, b2)`, `(a3, b3)` tied before every word and the pairs
`(m1, t1)`, `(m2, t2)`, `(m3, t3)` tied after every word -/
def PTie (a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (a : Word), R a a) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v')) →
    (∀ (a b c d e : Word), R (tri (tri a b c) d e) (tri a (tri b c d) e)) →
    (∀ (a b c d e : Word), R (tri a (tri b c d) e) (tri a b (tri c d e))) →
    (∀ (w : Word), R (tri a1 b1 w) (tri a2 b2 w)) →
    (∀ (w : Word), R (tri a2 b2 w) (tri a3 b3 w)) →
    (∀ (w : Word), R (tri w m1 t1) (tri w m2 t2)) →
    (∀ (w : Word), R (tri w m2 t2) (tri w m3 t3)) →
    R u v

theorem ptie_l1 {a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 : Word} (w : Word) :
    PTie a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 (tri a1 b1 w) (tri a2 b2 w) := fun _ _ _ _ _ _ l1 _ _ _ => l1 w

theorem ptie_l2 {a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 : Word} (w : Word) :
    PTie a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 (tri a2 b2 w) (tri a3 b3 w) := fun _ _ _ _ _ _ _ l2 _ _ => l2 w

theorem ptie_r1 {a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 : Word} (w : Word) :
    PTie a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 (tri w m1 t1) (tri w m2 t2) := fun _ _ _ _ _ _ _ _ r1 _ => r1 w

theorem ptie_r2 {a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 : Word} (w : Word) :
    PTie a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 (tri w m2 t2) (tri w m3 t3) := fun _ _ _ _ _ _ _ _ _ r2 => r2 w

/-- the tie of the TriStar is the tie of pairs at its one class, in front and behind -/
theorem star_ptie {x y z u v : Word} (h : StarTie x y z u v) : PTie x z y x z y x z y x z y u v :=
  fun R r m cg n1 n2 l1 l2 r1 r2 => h R r m cg n1 n2 l1 l2 r1 r2

theorem ptie_star {x y z u v : Word} (h : PTie x z y x z y x z y x z y u v) : StarTie x y z u v :=
  fun R r m cg n1 n2 l1 l2 r1 r2 => h R r m cg n1 n2 l1 l2 r1 r2

/-- a tie of pairs whose four ties hold in the tie of the TriStar is inside it -/
theorem ptie_in {x y z a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 u v : Word}
    (l1 : ∀ (w : Word), StarTie x y z (tri a1 b1 w) (tri a2 b2 w))
    (l2 : ∀ (w : Word), StarTie x y z (tri a2 b2 w) (tri a3 b3 w))
    (r1 : ∀ (w : Word), StarTie x y z (tri w m1 t1) (tri w m2 t2))
    (r2 : ∀ (w : Word), StarTie x y z (tri w m2 t2) (tri w m3 t3))
    (h : PTie a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 u v) : StarTie x y z u v :=
  h (StarTie x y z) srefl smeet scong sN12 sN23 l1 l2 r1 r2

/-! ## A step of the centre through the three places -/

/-- a step in front of the middle word passes behind the first place -/
theorem step_in (x z u c v : Word) : ETie (tri u (ls x z c) v) (tri (rs x z u) c v) := eback (eN12 u x z c v)

/-- the centre crosses the dual of the turn of a frame's load into the dual of the load -/
theorem Fr.crossd {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') :
    StarTie x y z (tri x z q') (tri p' x z) :=
  h (fun _ _ _ p' q' _ => StarTie x y z (tri x z q') (tri p' x z)) (cross_x x y z) (cross_y x y z) (cross_z x y z)

/-- a step behind the first place passes the middle load and becomes a step in front of the last place; the load
becomes the load whose turn it is -/
theorem step_c {x y z p q r p' q' r' : Word} (f : Fr x y z p q r p' q' r') (u v : Word) :
    StarTie x y z (tri (rs x z u) q' v) (tri u p' (ls x z v)) :=
  strans (estar (eN12 u x z q' v))
    (strans (scong (srefl u) (Fr.crossd f) (srefl v)) (estar (eN23 u p' x z v)))

theorem step_c2 {x y z p q r p' q' r' : Word} (f : Fr x y z p q r p' q' r') (u v : Word) :
    StarTie x y z (tri (rs x z (rs x z u)) q' v) (tri u r' (ls x z (ls x z v))) :=
  strans (step_c f (rs x z u) v) (step_c (Fr.rot (Fr.rot f)) u (ls x z v))

theorem step_c4 {x y z p q r p' q' r' : Word} (f : Fr x y z p q r p' q' r') (u v : Word) :
    StarTie x y z (tri (rs x z (rs x z (rs x z (rs x z u)))) q' v)
      (tri u p' (ls x z (ls x z (ls x z (ls x z v))))) :=
  strans (step_c2 f (rs x z (rs x z u)) v) (step_c2 (Fr.rot f) u (ls x z (ls x z v)))

/-- a step in front of the middle word and a step behind the last word leave as one step behind the word -/
theorem out1 (x z u m t : Word) : ETie (tri u (ls x z m) (rs x z t)) (rs x z (tri (rs x z u) m t)) :=
  eback (etrans (elift (tri u x z) m t x z) (eN12 u x z m (tri t x z)))

theorem out2 (x z u m t : Word) :
    ETie (tri u (ls x z (ls x z m)) (rs x z (rs x z t))) (rs x z (rs x z (tri (rs x z (rs x z u)) m t))) :=
  etrans (out1 x z u (ls x z m) (rs x z t)) (econg (out1 x z (rs x z u) m t) (erefl x) (erefl z))

/-! ## One step: the three pairs, and the lap as their centre -/

theorem lvl1 {x y z p q r p' q' r' : Word} (f : Fr x y z p q r p' q' r') (u w : Word) :
    StarTie x y z (tri (rs x z u) (ls x z q') w) (tri u r' (ls x z (ls x z w))) :=
  strans (estar (step_in x z (rs x z u) q' w)) (step_c2 f u w)

theorem half_l1 {x y z : Word} (w : Word) :
    StarTie x y z (tri (rs x z x) (ls x z y) w) (ls x z (ls x z (ls x z w))) := lvl1 (Fr.two x y z) x w

theorem half_l2 {x y z : Word} (w : Word) :
    StarTie x y z (tri (rs x z y) (ls x z z) w) (ls x z (ls x z (ls x z w))) :=
  strans (lvl1 (Fr.three x y z) y w) (sF_yx_xz _)

theorem half_l3 {x y z : Word} (w : Word) :
    StarTie x y z (tri (rs x z z) (ls x z x) w) (ls x z (ls x z (ls x z w))) :=
  strans (lvl1 (Fr.one x y z) z w) (sF_zy_xz _)

theorem half_r1 {x y z : Word} (w : Word) :
    StarTie x y z (tri w (ls x z y) (rs x z x)) (rs x z (rs x z (rs x z w))) :=
  strans (estar (out1 x z w y x)) (scong (sB_yx_xz (rs x z w)) (srefl x) (srefl z))

theorem half_r2 {x y z : Word} (w : Word) :
    StarTie x y z (tri w (ls x z z) (rs x z y)) (rs x z (rs x z (rs x z w))) :=
  strans (estar (out1 x z w z y)) (scong (sB_zy_xz (rs x z w)) (srefl x) (srefl z))

theorem half_r3 {x y z : Word} (w : Word) :
    StarTie x y z (tri w (ls x z x) (rs x z z)) (rs x z (rs x z (rs x z w))) := estar (out1 x z w x z)

/-- the loads followed by one step carry a tie of pairs whose centre is the lap -/
theorem rung1 {x y z u v : Word}
    (h : PTie (rs x z x) (ls x z y) (rs x z y) (ls x z z) (rs x z z) (ls x z x)
      (ls x z y) (rs x z x) (ls x z z) (rs x z y) (ls x z x) (rs x z z) u v) : StarTie x y z u v :=
  ptie_in (fun w => strans (half_l1 w) (sback (half_l2 w))) (fun w => strans (half_l2 w) (sback (half_l3 w)))
    (fun w => strans (half_r1 w) (sback (half_r2 w))) (fun w => strans (half_r2 w) (sback (half_r3 w))) h

/-! ## Two steps -/

theorem lvl2 {x y z p q r p' q' r' : Word} (f : Fr x y z p q r p' q' r') (u w : Word) :
    StarTie x y z (tri (rs x z (rs x z u)) (ls x z (ls x z q')) w)
      (tri u p' (ls x z (ls x z (ls x z (ls x z w))))) :=
  strans (estar (etrans (step_in x z (rs x z (rs x z u)) (ls x z q') w) (step_in x z (rs x z (rs x z (rs x z u))) q' w)))
    (step_c4 f u w)

theorem turn_l1 {x y z : Word} (w : Word) :
    StarTie x y z (tri (rs x z (rs x z y)) (ls x z (ls x z y)) w) (ls x z (ls x z (ls x z (ls x z (ls x z w))))) :=
  strans (lvl2 (Fr.two x y z) y w) (sF_yx_xz _)

theorem turn_l2 {x y z : Word} (w : Word) :
    StarTie x y z (tri (rs x z (rs x z x)) (ls x z (ls x z x)) w) (ls x z (ls x z (ls x z (ls x z (ls x z w))))) :=
  lvl2 (Fr.one x y z) x w

theorem turn_l3 {x y z : Word} (w : Word) :
    StarTie x y z (tri (rs x z (rs x z z)) (ls x z (ls x z z)) w) (ls x z (ls x z (ls x z (ls x z (ls x z w))))) :=
  strans (lvl2 (Fr.three x y z) z w) (sF_zy_xz _)

theorem turn_r1 {x y z : Word} (w : Word) :
    StarTie x y z (tri w (ls x z (ls x z x)) (rs x z (rs x z z))) (rs x z (rs x z (rs x z (rs x z (rs x z w))))) :=
  estar (out2 x z w x z)

theorem turn_r2 {x y z : Word} (w : Word) :
    StarTie x y z (tri w (ls x z (ls x z z)) (rs x z (rs x z y))) (rs x z (rs x z (rs x z (rs x z (rs x z w))))) :=
  strans (estar (out2 x z w z y))
    (scong (scong (sB_zy_xz (rs x z (rs x z w))) (srefl x) (srefl z)) (srefl x) (srefl z))

theorem turn_r3 {x y z : Word} (w : Word) :
    StarTie x y z (tri w (ls x z (ls x z y)) (rs x z (rs x z x))) (rs x z (rs x z (rs x z (rs x z (rs x z w))))) :=
  strans (estar (out2 x z w y x))
    (scong (scong (sB_yx_xz (rs x z (rs x z w))) (srefl x) (srefl z)) (srefl x) (srefl z))

/-- the loads followed by two steps carry a tie of pairs -/
theorem rung2 {x y z u v : Word}
    (h : PTie (rs x z (rs x z y)) (ls x z (ls x z y)) (rs x z (rs x z x)) (ls x z (ls x z x))
      (rs x z (rs x z z)) (ls x z (ls x z z)) (ls x z (ls x z x)) (rs x z (rs x z z))
      (ls x z (ls x z z)) (rs x z (rs x z y)) (ls x z (ls x z y)) (rs x z (rs x z x)) u v) :
    StarTie x y z u v :=
  ptie_in (fun w => strans (turn_l1 w) (sback (turn_l2 w))) (fun w => strans (turn_l2 w) (sback (turn_l3 w)))
    (fun w => strans (turn_r1 w) (sback (turn_r2 w))) (fun w => strans (turn_r2 w) (sback (turn_r3 w))) h

/-! ## Three steps: the lap keeps every tie of pairs -/

theorem written_ls3 {x y z u : Word} (hu : Written x y z u) : Written x y z (ls x z (ls x z (ls x z u))) :=
  Written.tri (Written.left x y z) (Written.right x y z)
    (Written.tri (Written.left x y z) (Written.right x y z)
      (Written.tri (Written.left x y z) (Written.right x y z) hu))

/-- six steps behind a written word are six in front -/
theorem lap6 {x y z u : Word} (hu : Written x y z u) :
    StarTie x y z (rs x z (rs x z (rs x z (rs x z (rs x z (rs x z u))))))
      (ls x z (ls x z (ls x z (ls x z (ls x z (ls x z u)))))) :=
  strans (scong (scong (scong (sback (lap_central hu)) (srefl x) (srefl z)) (srefl x) (srefl z)) (srefl x) (srefl z))
    (sback (lap_central (written_ls3 hu)))

/-- three steps behind a written word and three in front of a word, before a word: six steps in front -/
theorem lap_left {x y z u : Word} (hu : Written x y z u) (a w : Word) :
    StarTie x y z (tri (rs x z (rs x z (rs x z u))) (ls x z (ls x z (ls x z a))) w)
      (ls x z (ls x z (ls x z (ls x z (ls x z (ls x z (tri u a w))))))) :=
  strans (estar (etrans (step_in x z (rs x z (rs x z (rs x z u))) (ls x z (ls x z a)) w)
      (etrans (step_in x z (rs x z (rs x z (rs x z (rs x z u)))) (ls x z a) w)
        (step_in x z (rs x z (rs x z (rs x z (rs x z (rs x z u))))) a w))))
    (strans (scong (lap6 hu) (srefl a) (srefl w))
      (estar (etrans (eback (left_out3 (ls x z (ls x z (ls x z u))) a w))
        (econg (erefl x) (erefl z) (econg (erefl x) (erefl z) (econg (erefl x) (erefl z)
          (eback (left_out3 u a w))))))))

/-- three steps in front of a written word and three behind a written word, after a word: six steps behind -/
theorem lap_right {x y z m t : Word} (hm : Written x y z m) (ht : Written x y z t) (w : Word) :
    StarTie x y z (tri w (ls x z (ls x z (ls x z m))) (rs x z (rs x z (rs x z t))))
      (rs x z (rs x z (rs x z (rs x z (rs x z (rs x z (tri w m t))))))) :=
  strans (estar (etrans (out1 x z w (ls x z (ls x z m)) (rs x z (rs x z t)))
      (econg (out2 x z (rs x z w) m t) (erefl x) (erefl z))))
    (scong (scong (scong
      (strans (estar (right_in3 w m t))
        (strans (scong (srefl w) (lap_central hm) (srefl t))
          (strans (estar (left_mid3 w m t))
            (strans (scong (srefl w) (srefl m) (lap_central ht)) (estar (right_out3 w m t))))))
      (srefl x) (srefl z)) (srefl x) (srefl z)) (srefl x) (srefl z))

theorem ls6 {x y z u v : Word} (h : StarTie x y z u v) :
    StarTie x y z (ls x z (ls x z (ls x z (ls x z (ls x z (ls x z u))))))
      (ls x z (ls x z (ls x z (ls x z (ls x z (ls x z v)))))) :=
  scong (srefl x) (srefl z) (scong (srefl x) (srefl z) (scong (srefl x) (srefl z)
    (scong (srefl x) (srefl z) (scong (srefl x) (srefl z) (scong (srefl x) (srefl z) h)))))

theorem rs6 {x y z u v : Word} (h : StarTie x y z u v) :
    StarTie x y z (rs x z (rs x z (rs x z (rs x z (rs x z (rs x z u))))))
      (rs x z (rs x z (rs x z (rs x z (rs x z (rs x z v)))))) :=
  scong (scong (scong (scong (scong (scong h (srefl x) (srefl z)) (srefl x) (srefl z)) (srefl x) (srefl z))
    (srefl x) (srefl z)) (srefl x) (srefl z)) (srefl x) (srefl z)

/-- whatever tie of pairs written words carry, the same words with three steps behind the first of each pair and
three in front of the second carry it -/
theorem lap_shift {x y z a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 u v : Word}
    (ha1 : Written x y z a1) (ha2 : Written x y z a2) (ha3 : Written x y z a3)
    (hm1 : Written x y z m1) (ht1 : Written x y z t1) (hm2 : Written x y z m2) (ht2 : Written x y z t2)
    (hm3 : Written x y z m3) (ht3 : Written x y z t3)
    (h0 : ∀ (u v : Word), PTie a1 b1 a2 b2 a3 b3 m1 t1 m2 t2 m3 t3 u v → StarTie x y z u v)
    (h : PTie (rs x z (rs x z (rs x z a1))) (ls x z (ls x z (ls x z b1)))
      (rs x z (rs x z (rs x z a2))) (ls x z (ls x z (ls x z b2)))
      (rs x z (rs x z (rs x z a3))) (ls x z (ls x z (ls x z b3)))
      (ls x z (ls x z (ls x z m1))) (rs x z (rs x z (rs x z t1)))
      (ls x z (ls x z (ls x z m2))) (rs x z (rs x z (rs x z t2)))
      (ls x z (ls x z (ls x z m3))) (rs x z (rs x z (rs x z t3))) u v) :
    StarTie x y z u v :=
  ptie_in
    (fun w => strans (lap_left ha1 b1 w) (strans (ls6 (h0 _ _ (ptie_l1 w))) (sback (lap_left ha2 b2 w))))
    (fun w => strans (lap_left ha2 b2 w) (strans (ls6 (h0 _ _ (ptie_l2 w))) (sback (lap_left ha3 b3 w))))
    (fun w => strans (lap_right hm1 ht1 w) (strans (rs6 (h0 _ _ (ptie_r1 w))) (sback (lap_right hm2 ht2 w))))
    (fun w => strans (lap_right hm2 ht2 w) (strans (rs6 (h0 _ _ (ptie_r2 w))) (sback (lap_right hm3 ht3 w))))
    h

/-- the tie of pairs `PTie` at the TriStar's pairs moved by three steps (in front of a word, three steps behind the
first member and three in front of the second; behind a word, the other way round) is inside the tie of the TriStar
-/
theorem rung3 {x y z u v : Word}
    (h : PTie (rs x z (rs x z (rs x z x))) (ls x z (ls x z (ls x z z)))
      (rs x z (rs x z (rs x z y))) (ls x z (ls x z (ls x z x)))
      (rs x z (rs x z (rs x z z))) (ls x z (ls x z (ls x z y)))
      (ls x z (ls x z (ls x z x))) (rs x z (rs x z (rs x z z)))
      (ls x z (ls x z (ls x z y))) (rs x z (rs x z (rs x z x)))
      (ls x z (ls x z (ls x z z))) (rs x z (rs x z (rs x z y))) u v) : StarTie x y z u v :=
  lap_shift (Written.left x y z) (Written.mid x y z) (Written.right x y z)
    (Written.left x y z) (Written.right x y z) (Written.mid x y z) (Written.left x y z)
    (Written.right x y z) (Written.mid x y z) (fun _ _ k => ptie_star k) h

/-! ## The three squares, in the order of the turn, are the lap -/

theorem pure1 {x y z : Word} (w : Word) :
    StarTie x y z (tri z z (tri y y (tri x x w))) (ls x z (ls x z (ls x z w))) :=
  strans (sbpair (sB_zy_yx z))
    (strans (sF_zy_xz _)
    (strans (spush (sbpair (sB_yx_zy x)))
    (spush (spush (sF_yx_xz _)))))

theorem pure2 {x y z : Word} (w : Word) :
    StarTie x y z (tri y y (tri x x (tri z z w))) (ls x z (ls x z (ls x z w))) :=
  strans (sbpair (sB_yx_xz y))
    (strans (sF_yx_xz _)
    (strans (spush (sbpair (sB_xz_yx z)))
    (spush (sF_zy_xz _))))

theorem pure3 {x y z : Word} (w : Word) :
    StarTie x y z (tri x x (tri z z (tri y y w))) (ls x z (ls x z (ls x z w))) :=
  strans (sbpair (sB_xz_zy x))
    (strans (spush (sbpair (sB_zy_xz y)))
    (strans (spush (sF_yx_xz _))
    (spush (spush (sF_zy_xz _)))))

/-! ## The three cycles -/

/-- a word, its turn and the turn of its turn, whose turn is the word -/
def Cyc (x y z w0 w1 w2 : Word) : Prop :=
  ∀ (Q : Word → Word → Word → Prop), Q x z y → Q z y x → Q y x z →
    (∀ (u0 u1 u2 c0 c1 c2 v0 v1 v2 : Word), Q u0 u1 u2 → Q c0 c1 c2 → Q v0 v1 v2 →
      Q (tri u0 c0 v0) (tri u1 c1 v1) (tri u2 c2 v2)) → Q w0 w1 w2

theorem Cyc.x (x y z : Word) : Cyc x y z x z y := fun _ h _ _ _ => h

theorem Cyc.z (x y z : Word) : Cyc x y z z y x := fun _ _ h _ _ => h

theorem Cyc.y (x y z : Word) : Cyc x y z y x z := fun _ _ _ h _ => h

theorem Cyc.tri {x y z u0 u1 u2 c0 c1 c2 v0 v1 v2 : Word} (hu : Cyc x y z u0 u1 u2) (hc : Cyc x y z c0 c1 c2)
    (hv : Cyc x y z v0 v1 v2) : Cyc x y z (tri u0 c0 v0) (tri u1 c1 v1) (tri u2 c2 v2) :=
  fun Q a b d t => t u0 u1 u2 c0 c1 c2 v0 v1 v2 (hu Q a b d t) (hc Q a b d t) (hv Q a b d t)

/-- the cycle from its second word, and from its third -/
theorem Cyc.both {x y z w0 w1 w2 : Word} (h : Cyc x y z w0 w1 w2) :
    ∀ (S : Prop), (Cyc x y z w1 w2 w0 → Cyc x y z w2 w0 w1 → S) → S :=
  h (fun w0 w1 w2 => ∀ (S : Prop), (Cyc x y z w1 w2 w0 → Cyc x y z w2 w0 w1 → S) → S)
    (fun _ k => k (Cyc.z x y z) (Cyc.y x y z))
    (fun _ k => k (Cyc.y x y z) (Cyc.x x y z))
    (fun _ k => k (Cyc.x x y z) (Cyc.z x y z))
    (fun _ _ _ _ _ _ _ _ _ iu ic iv S k =>
      iu S (fun u1 u2 => ic S (fun c1 c2 => iv S (fun v1 v2 =>
        k (Cyc.tri u1 c1 v1) (Cyc.tri u2 c2 v2)))))

theorem Cyc.rot {x y z w0 w1 w2 : Word} (h : Cyc x y z w0 w1 w2) : Cyc x y z w1 w2 w0 :=
  Cyc.both h (Cyc x y z w1 w2 w0) (fun a _ => a)

/-- each word of the cycle is the turn of the one before -/
theorem Cyc.turns {x y z w0 w1 w2 : Word} (h : Cyc x y z w0 w1 w2) :
    ∀ (S : Prop), (Turn x y z w0 w1 → Turn x y z w1 w2 → Turn x y z w2 w0 → S) → S :=
  h (fun w0 w1 w2 => ∀ (S : Prop), (Turn x y z w0 w1 → Turn x y z w1 w2 → Turn x y z w2 w0 → S) → S)
    (fun _ k => k (Turn.x x y z) (Turn.z x y z) (Turn.y x y z))
    (fun _ k => k (Turn.z x y z) (Turn.y x y z) (Turn.x x y z))
    (fun _ k => k (Turn.y x y z) (Turn.x x y z) (Turn.z x y z))
    (fun _ _ _ _ _ _ _ _ _ iu ic iv S k =>
      iu S (fun u01 u12 u20 => ic S (fun c01 c12 c20 => iv S (fun v01 v12 v20 =>
        k (Turn.tri u01 c01 v01) (Turn.tri u12 c12 v12) (Turn.tri u20 c20 v20)))))

/-- every written word has its cycle -/
theorem cyc_all {x y z w : Word} (hw : Written x y z w) :
    ∀ (S : Prop), (∀ (w1 w2 : Word), Cyc x y z w w1 w2 → S) → S :=
  hw (fun w => ∀ (S : Prop), (∀ (w1 w2 : Word), Cyc x y z w w1 w2 → S) → S)
    (fun _ k => k z y (Cyc.x x y z))
    (fun _ k => k x z (Cyc.y x y z))
    (fun _ k => k y x (Cyc.z x y z))
    (fun _ _ _ iu ic iv S k =>
      iu S (fun u1 u2 hu => ic S (fun c1 c2 hc => iv S (fun v1 v2 hv =>
        k (tri u1 c1 v1) (tri u2 c2 v2) (Cyc.tri hu hc hv)))))

/-- a step in front of each word of the cycle is a step behind the next -/
theorem cyc_steps {x y z w0 w1 w2 : Word} (h : Cyc x y z w0 w1 w2) :
    ∀ (S : Prop), (StarTie x y z (ls x z w0) (rs x z w1) → StarTie x y z (ls x z w1) (rs x z w2) →
      StarTie x y z (ls x z w2) (rs x z w0) → S) → S :=
  fun S k => Cyc.turns h S (fun t01 t12 t20 => k (cross_all t01) (cross_all t12) (cross_all t20))

/-- three steps in front of a word of a cycle are three behind -/
theorem cyc_lap {x y z w0 w1 w2 : Word} (h : Cyc x y z w0 w1 w2) :
    StarTie x y z (ls x z (ls x z (ls x z w0))) (rs x z (rs x z (rs x z w0))) :=
  cyc_steps h (StarTie x y z (ls x z (ls x z (ls x z w0))) (rs x z (rs x z (rs x z w0))))
    (fun h1 h2 h3 => lap_of_cycle h1 h2 h3)

/-! ## The lap read back -/

/-- the tie of the TriStar with its lap read back: two words that are tied behind three steps of the centre are
tied. The read-back is in front only, so the rules are not closed under the mirror -/
def LapTie (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (a : Word), R a a) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v')) →
    (∀ (a b c d e : Word), R (tri (tri a b c) d e) (tri a (tri b c d) e)) →
    (∀ (a b c d e : Word), R (tri a (tri b c d) e) (tri a b (tri c d e))) →
    (∀ (w : Word), R (tri x z w) (tri y x w)) →
    (∀ (w : Word), R (tri y x w) (tri z y w)) →
    (∀ (w : Word), R (tri w x z) (tri w y x)) →
    (∀ (w : Word), R (tri w y x) (tri w z y)) →
    (∀ {u u' : Word}, R (ls x z (ls x z (ls x z u))) (ls x z (ls x z (ls x z u'))) → R u u') →
    R u v

theorem lrefl {x y z : Word} (a : Word) : LapTie x y z a a := fun _ r _ _ _ _ _ _ _ _ _ => r a

theorem lmeet {x y z s a c : Word} (h : LapTie x y z s a) (k : LapTie x y z s c) : LapTie x y z a c :=
  fun R r m cg n1 n2 l1 l2 r1 r2 lp => m (h R r m cg n1 n2 l1 l2 r1 r2 lp) (k R r m cg n1 n2 l1 l2 r1 r2 lp)

theorem lback {x y z a b : Word} (h : LapTie x y z a b) : LapTie x y z b a := lmeet h (lrefl a)

theorem ltrans {x y z a b c : Word} (h : LapTie x y z a b) (k : LapTie x y z b c) : LapTie x y z a c :=
  lmeet (lback h) k

theorem lcong {x y z u u' c c' v v' : Word} (hu : LapTie x y z u u') (hc : LapTie x y z c c')
    (hv : LapTie x y z v v') : LapTie x y z (tri u c v) (tri u' c' v') :=
  fun R r m cg n1 n2 l1 l2 r1 r2 lp =>
    cg (hu R r m cg n1 n2 l1 l2 r1 r2 lp) (hc R r m cg n1 n2 l1 l2 r1 r2 lp) (hv R r m cg n1 n2 l1 l2 r1 r2 lp)

theorem lstar {x y z u v : Word} (h : StarTie x y z u v) : LapTie x y z u v :=
  fun R r m cg n1 n2 l1 l2 r1 r2 _ => h R r m cg n1 n2 l1 l2 r1 r2

theorem lap_read {x y z u u' : Word}
    (h : LapTie x y z (ls x z (ls x z (ls x z u))) (ls x z (ls x z (ls x z u')))) : LapTie x y z u u' :=
  fun R r m cg n1 n2 l1 l2 r1 r2 lp => lp (h R r m cg n1 n2 l1 l2 r1 r2 lp)

/-- the lap read back reads back the step of the centre in front -/
theorem lap_front {x y z u u' : Word} (h : LapTie x y z (tri x z u) (tri x z u')) : LapTie x y z u u' :=
  lap_read (lcong (lrefl x) (lrefl z) (lcong (lrefl x) (lrefl z) h))

/-- and the step behind, at written words -/
theorem lap_behind {x y z u u' : Word} (hu : Written x y z u) (hu' : Written x y z u')
    (h : LapTie x y z (tri u x z) (tri u' x z)) : LapTie x y z u u' :=
  lap_read (ltrans (lstar (lap_central hu))
    (ltrans (lcong (lcong h (lrefl x) (lrefl z)) (lrefl x) (lrefl z)) (lback (lstar (lap_central hu')))))

/-- the first pair of the first rung, `[X Y w]` with `X = [x x z]` and `Y = [x z y]`, is read back -/
theorem meet_read {x y z u u' : Word}
    (h : LapTie x y z (tri (rs x z x) (ls x z y) u) (tri (rs x z x) (ls x z y) u')) : LapTie x y z u u' :=
  lap_read (ltrans (lback (lstar (half_l1 u))) (ltrans h (lstar (half_l1 u'))))

/-- the tie whose lap is read back is inside the tie whose two steps are -/
theorem laptie_rtie {x y z u v : Word} (h : LapTie x y z u v) : RTie x y z u v :=
  h (RTie x y z) rrefl rmeet rcong (fun a b c d e => ret (eN12 a b c d e))
    (fun a b c d e => ret (eN23 a b c d e)) (fun w => rstar (sF_xz_yx w)) (fun w => rstar (sF_yx_zy w))
    (fun w => rstar (sB_xz_yx w)) (fun w => rstar (sB_yx_zy w))
    (fun k => read_front (read_front (read_front k)))

end Centre

#print axioms Centre.ptie_l1
#print axioms Centre.ptie_l2
#print axioms Centre.ptie_r1
#print axioms Centre.ptie_r2
#print axioms Centre.star_ptie
#print axioms Centre.ptie_star
#print axioms Centre.ptie_in
#print axioms Centre.step_in
#print axioms Centre.Fr.crossd
#print axioms Centre.step_c
#print axioms Centre.step_c2
#print axioms Centre.step_c4
#print axioms Centre.out1
#print axioms Centre.out2
#print axioms Centre.lvl1
#print axioms Centre.half_l1
#print axioms Centre.half_l2
#print axioms Centre.half_l3
#print axioms Centre.half_r1
#print axioms Centre.half_r2
#print axioms Centre.half_r3
#print axioms Centre.rung1
#print axioms Centre.lvl2
#print axioms Centre.turn_l1
#print axioms Centre.turn_l2
#print axioms Centre.turn_l3
#print axioms Centre.turn_r1
#print axioms Centre.turn_r2
#print axioms Centre.turn_r3
#print axioms Centre.rung2
#print axioms Centre.written_ls3
#print axioms Centre.lap6
#print axioms Centre.lap_left
#print axioms Centre.lap_right
#print axioms Centre.ls6
#print axioms Centre.rs6
#print axioms Centre.lap_shift
#print axioms Centre.rung3
#print axioms Centre.pure1
#print axioms Centre.pure2
#print axioms Centre.pure3
#print axioms Centre.Cyc.x
#print axioms Centre.Cyc.z
#print axioms Centre.Cyc.y
#print axioms Centre.Cyc.tri
#print axioms Centre.Cyc.both
#print axioms Centre.Cyc.rot
#print axioms Centre.Cyc.turns
#print axioms Centre.cyc_all
#print axioms Centre.cyc_steps
#print axioms Centre.cyc_lap
#print axioms Centre.lrefl
#print axioms Centre.lmeet
#print axioms Centre.lback
#print axioms Centre.ltrans
#print axioms Centre.lcong
#print axioms Centre.lstar
#print axioms Centre.lap_read
#print axioms Centre.lap_front
#print axioms Centre.lap_behind
#print axioms Centre.meet_read
#print axioms Centre.laptie_rtie
