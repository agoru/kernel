module

prelude
public import Letters3

/-!
# The centre tie on three letters: the meets, the crossings and the lap as theorems

The words `x`, `y`, `z` are any three words, used as the three legs of a TriStar: `x` and `z` the two duals, `y` the
self-dual one. `[u c w]` is `tri u c w`, every place read alike.

**The tie.** `StarTie x y z` is the positive tie (`ETie`'s rules: the congruence and the nesting tie) with one more
tie, the centre, said on the two sides of the act:

    [x z w] ~ [y x w] ~ [z y w]            the centre in front, at every word w
    [w x z] ~ [w y x] ~ [w z y]            the centre behind, at every word w

Each side ties three pairs of letters, `xz`, `yx`, `zy`, in which every letter stands once in each place: the centre
is a pair of two different legs, three times. The two sides are each other's image under the duality of the frame
(`x <-> z`, `y` kept, each triplet read backwards), so the tie is self-dual. Every rule ties two words of one number of
letters, so the tie has no rule that ties a word to a word holding it.

**What is proved here, from the tie alone** (no cancellation, no meet posited):
- `sF_*`, `sB_*`: the twelve ties of two writings of the centre, in front and behind; `slift`, `spush`, `sbpair`.
- `atom_left`, `atom_right`, `meet_duals`: `[x z x] ~ [z y x] ~ [z x z]`: the meet of the dual pair, tied to the word
  of the three legs.
- `meet_left`, `meet_right`: `[x y x] ~ [y x y]` and `[y z y] ~ [z y z]`: the meet at the two other pairs.
- `cross_x`, `cross_z`, `cross_y`: the centre `xz` crosses each leg into the next, `[x z x] ~ [z x z]`,
  `[x z z] ~ [y x z]`, `[x z y] ~ [x x z]`. A crossing is one word read on its two sides; the three crossings are the
  three meets.
- `lap_of_cycle`, `lap_x`, `lap_y`, `lap_z`, `lap_central`: three crossings bring a leg back. Three steps of the centre
  in front are three behind, at each leg and at every word written from the three legs.
- `left_out`, `right_in`, `left_mid`, `right_out` and their threefold forms: a pair and its mirror pass across a
  triplet, by the nesting tie alone; `cube`, `cube_right`.
- `undo3_meet`, `odnu3_meet`: three steps of `xz` and three of `zx` are tied, in front of every word and behind it.
- `pair_reverses`: in any relation with the meet, the congruence through the mirror and the nesting tie `N2 ~ N3`, a
  tie of two pairs at every word holds, read through the mirror, inside every word.
- `estar`, `star_collapse`: the positive tie is inside the tie, and at one letter (`x = y = z`) the tie is the
  positive tie: the centre says nothing at one letter.
- `duals_one`: with the cancellation of a first place, if the two duals are one word, the self-dual leg is tied to it.

A variable that stands both inside a middle place and outside one is quantified with its mirror, through `Dual`.

What is not here: that the three legs are apart, that the period is 3 and not 1, the counts of classes. They are
statements about a model, never theorems of the tie.

Under `prelude`: no inductive type, no recursor, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Centre

open Word

/-- the tie of the TriStar `(x, y, z)`: the positive tie with the centre on its two sides -/
def StarTie (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (a : Word), R a a) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v')) →
    (∀ (a b c d e : Word), R (tri (tri a b c) d e) (tri a (tri b c d) e)) →
    (∀ (a b c d e : Word), R (tri a (tri b c d) e) (tri a b (tri c d e))) →
    (∀ (w : Word), R (tri x z w) (tri y x w)) →
    (∀ (w : Word), R (tri y x w) (tri z y w)) →
    (∀ (w : Word), R (tri w x z) (tri w y x)) →
    (∀ (w : Word), R (tri w y x) (tri w z y)) →
    R u v

section
variable {x y z : Word}

theorem srefl (a : Word) : StarTie x y z a a := fun _ r _ _ _ _ _ _ _ _ => r a

theorem smeet {s a c : Word} (h : StarTie x y z s a) (k : StarTie x y z s c) : StarTie x y z a c :=
  fun R r m cg n1 n2 l1 l2 r1 r2 => m (h R r m cg n1 n2 l1 l2 r1 r2) (k R r m cg n1 n2 l1 l2 r1 r2)

theorem sback {a b : Word} (h : StarTie x y z a b) : StarTie x y z b a := smeet h (srefl a)

theorem strans {a b c : Word} (h : StarTie x y z a b) (k : StarTie x y z b c) : StarTie x y z a c :=
  smeet (sback h) k

theorem scong {u u' c c' v v' : Word} (hu : StarTie x y z u u') (hc : StarTie x y z c c')
    (hv : StarTie x y z v v') : StarTie x y z (tri u c v) (tri u' c' v') :=
  fun R r m cg n1 n2 l1 l2 r1 r2 =>
    cg (hu R r m cg n1 n2 l1 l2 r1 r2) (hc R r m cg n1 n2 l1 l2 r1 r2) (hv R r m cg n1 n2 l1 l2 r1 r2)

theorem sN12 (a b c d e : Word) : StarTie x y z (tri (tri a b c) d e) (tri a (tri b c d) e) :=
  fun _ _ _ _ n1 _ _ _ _ _ => n1 a b c d e

theorem sN23 (a b c d e : Word) : StarTie x y z (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  fun _ _ _ _ _ n2 _ _ _ _ => n2 a b c d e

/-- the lift: `[[a b c] d e] ~ [a b [c d e]]` -/
theorem slift (a b c d e : Word) : StarTie x y z (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  strans (sN12 a b c d e) (sN23 a b c d e)

/-- congruence in the last place, the first two kept -/
theorem spush {a b u v : Word} (h : StarTie x y z u v) : StarTie x y z (tri a b u) (tri a b v) :=
  scong (srefl a) (srefl b) h

/-- a back pair inside a right comb: `[l a [b q r]] ~ [l a' [b' q r]]` from `[l a b] ~ [l a' b']`, by the lift -/
theorem sbpair {l a b a' b' q r : Word} (h : StarTie x y z (tri l a b) (tri l a' b')) :
    StarTie x y z (tri l a (tri b q r)) (tri l a' (tri b' q r)) :=
  strans (sback (slift l a b q r)) (strans (scong h (srefl q) (srefl r)) (slift l a' b' q r))

/-! ## The twelve ties of two writings of the centre -/

theorem sF_xz_yx (w : Word) : StarTie x y z (tri x z w) (tri y x w) := fun _ _ _ _ _ _ l1 _ _ _ => l1 w
theorem sF_yx_zy (w : Word) : StarTie x y z (tri y x w) (tri z y w) := fun _ _ _ _ _ _ _ l2 _ _ => l2 w
theorem sB_xz_yx (w : Word) : StarTie x y z (tri w x z) (tri w y x) := fun _ _ _ _ _ _ _ _ r1 _ => r1 w
theorem sB_yx_zy (w : Word) : StarTie x y z (tri w y x) (tri w z y) := fun _ _ _ _ _ _ _ _ _ r2 => r2 w
theorem sF_xz_zy (w : Word) : StarTie x y z (tri x z w) (tri z y w) := strans (sF_xz_yx w) (sF_yx_zy w)
theorem sF_yx_xz (w : Word) : StarTie x y z (tri y x w) (tri x z w) := sback (sF_xz_yx w)
theorem sF_zy_yx (w : Word) : StarTie x y z (tri z y w) (tri y x w) := sback (sF_yx_zy w)
theorem sF_zy_xz (w : Word) : StarTie x y z (tri z y w) (tri x z w) := sback (sF_xz_zy w)
theorem sB_xz_zy (w : Word) : StarTie x y z (tri w x z) (tri w z y) := strans (sB_xz_yx w) (sB_yx_zy w)
theorem sB_yx_xz (w : Word) : StarTie x y z (tri w y x) (tri w x z) := sback (sB_xz_yx w)
theorem sB_zy_yx (w : Word) : StarTie x y z (tri w z y) (tri w y x) := sback (sB_yx_zy w)
theorem sB_zy_xz (w : Word) : StarTie x y z (tri w z y) (tri w x z) := sback (sB_xz_zy w)

/-- the positive tie is inside the tie of every TriStar -/
theorem estar {u v : Word} (h : ETie u v) : StarTie x y z u v :=
  h (StarTie x y z) srefl smeet scong sN12 sN23

end

/-- at one letter the tie is the positive tie: the centre says nothing there -/
theorem star_collapse {a u v : Word} (h : StarTie a a a u v) : ETie u v :=
  h ETie erefl emeet econg eN12 eN23 (fun _ => erefl _) (fun _ => erefl _) (fun _ => erefl _) (fun _ => erefl _)

/-! ## The three meets and the crossings -/

/-- the meet of the dual pair `xzx` is tied to the TriStar word `zyx` -/
theorem atom_left (x y z : Word) :
    StarTie x y z (tri x z x) (tri z y x) :=
  sF_xz_zy _

/-- the meet of the dual pair `zxz` is tied to the TriStar word `zyx` -/
theorem atom_right (x y z : Word) :
    StarTie x y z (tri z x z) (tri z y x) :=
  sB_xz_yx z

/-- the meet of the dual pair: `xzx ~ zxz` -/
theorem meet_duals (x y z : Word) :
    StarTie x y z (tri x z x) (tri z x z) :=
  strans (sF_xz_zy _)
    (sB_yx_xz z)

/-- the meet of `x` and the self-dual leg: `xyx ~ yxy` -/
theorem meet_left (x y z : Word) :
    StarTie x y z (tri x y x) (tri y x y) :=
  strans (sB_yx_zy x)
    (sF_xz_yx _)

/-- the meet of the self-dual leg and `z`: `yzy ~ zyz` -/
theorem meet_right (x y z : Word) :
    StarTie x y z (tri y z y) (tri z y z) :=
  strans (sB_zy_xz y)
    (sF_yx_zy _)

/-- the centre `xz` crosses `x` into `z`: `xz.x ~ z.xz` -/
theorem cross_x (x y z : Word) :
    StarTie x y z (tri x z x) (tri z x z) :=
  strans (sF_xz_zy _)
    (sB_yx_xz z)

/-- the centre `xz` crosses `z` into `y`: `xz.z ~ y.xz` -/
theorem cross_z (x y z : Word) :
    StarTie x y z (tri x z z) (tri y x z) :=
  sF_xz_yx _

/-- the centre `xz` crosses `y` into `x`: `xz.y ~ x.xz` -/
theorem cross_y (x y z : Word) :
    StarTie x y z (tri x z y) (tri x x z) :=
  sB_zy_xz x

/-- three crossings bring a leg back: if the centre crosses `a` into `b`, `b` into `c` and `c` into `a`, three steps of
the centre in front of `a` are three behind it -/
theorem lap_of_cycle {x y z a b c : Word} (h1 : StarTie x y z (tri x z a) (tri b x z))
    (h2 : StarTie x y z (tri x z b) (tri c x z)) (h3 : StarTie x y z (tri x z c) (tri a x z)) :
    StarTie x y z (tri x z (tri x z (tri x z a))) (tri (tri (tri a x z) x z) x z) :=
  strans (spush (spush h1))
    (strans (spush (sback (slift x z b x z)))
      (strans (spush (scong h2 (srefl x) (srefl z)))
        (strans (sback (slift x z (tri c x z) x z))
          (strans (scong (sback (slift x z c x z)) (srefl x) (srefl z))
            (scong (scong h3 (srefl x) (srefl z)) (srefl x) (srefl z))))))

theorem lap_x (x y z : Word) :
    StarTie x y z (tri x z (tri x z (tri x z x))) (tri (tri (tri x x z) x z) x z) :=
  lap_of_cycle (cross_x x y z) (cross_z x y z) (cross_y x y z)

theorem lap_z (x y z : Word) :
    StarTie x y z (tri x z (tri x z (tri x z z))) (tri (tri (tri z x z) x z) x z) :=
  lap_of_cycle (cross_z x y z) (cross_y x y z) (cross_x x y z)

theorem lap_y (x y z : Word) :
    StarTie x y z (tri x z (tri x z (tri x z y))) (tri (tri (tri y x z) x z) x z) :=
  lap_of_cycle (cross_y x y z) (cross_x x y z) (cross_z x y z)

/-! ## The lap is central at every written word

Four moves of a pair across a triplet, in the positive tie alone. Each is stated at a pair and its mirror (`Dual`);
the tie holds at every pair, by the nesting tie alone. -/

section
variable {x y z : Word}

/-- a pair leaves the first place -/
theorem left_out {a a' : Word} (_h : Dual x y z a a') (u c v : Word) :
    ETie (tri a a' (tri u c v)) (tri (tri a a' u) c v) := eback (elift a a' u c v)

/-- a pair passes from the end of the first place to the front of the middle place -/
theorem right_in {b b' : Word} (_h : Dual x y z b b') (u c v : Word) :
    ETie (tri (tri u b' b) c v) (tri u (tri b' b c) v) := eN12 u b' b c v

/-- a pair passes from the end of the middle place to the front of the last place -/
theorem left_mid {a a' : Word} (_h : Dual x y z a a') (u c v : Word) :
    ETie (tri u (tri c a a') v) (tri u c (tri a a' v)) := eN23 u c a a' v

/-- a pair leaves the last place -/
theorem right_out {b b' : Word} (_h : Dual x y z b b') (u c v : Word) :
    ETie (tri u c (tri v b' b)) (tri (tri u c v) b' b) := eback (elift u c v b' b)

theorem left_out3 {a a' : Word} (h : Dual x y z a a') (u c v : Word) :
    ETie (tri a a' (tri a a' (tri a a' (tri u c v)))) (tri (tri a a' (tri a a' (tri a a' u))) c v) :=
  etrans (econg (erefl a) (erefl a') (econg (erefl a) (erefl a') (left_out h u c v)))
    (etrans (econg (erefl a) (erefl a') (left_out h (tri a a' u) c v)) (left_out h (tri a a' (tri a a' u)) c v))

theorem right_in3 {b b' : Word} (h : Dual x y z b b') (u c v : Word) :
    ETie (tri (tri (tri (tri u b' b) b' b) b' b) c v) (tri u (tri b' b (tri b' b (tri b' b c))) v) :=
  etrans (right_in h (tri (tri u b' b) b' b) c v)
    (etrans (right_in h (tri u b' b) (tri b' b c) v) (right_in h u (tri b' b (tri b' b c)) v))

theorem left_mid3 {a a' : Word} (h : Dual x y z a a') (u c v : Word) :
    ETie (tri u (tri (tri (tri c a a') a a') a a') v) (tri u c (tri a a' (tri a a' (tri a a' v)))) :=
  etrans (left_mid h u (tri (tri c a a') a a') v)
    (etrans (left_mid h u (tri c a a') (tri a a' v)) (left_mid h u c (tri a a' (tri a a' v))))

theorem right_out3 {b b' : Word} (h : Dual x y z b b') (u c v : Word) :
    ETie (tri u c (tri (tri (tri v b' b) b' b) b' b)) (tri (tri (tri (tri u c v) b' b) b' b) b' b) :=
  etrans (right_out h u c (tri (tri v b' b) b' b))
    (etrans (econg (right_out h u c (tri v b' b)) (erefl b') (erefl b))
      (econg (econg (right_out h u c v) (erefl b') (erefl b)) (erefl b') (erefl b)))

/-- three steps of the centre in front are three behind at every word written from the three legs -/
theorem lap_central {w : Word} (hw : Written x y z w) :
    StarTie x y z (tri x z (tri x z (tri x z w))) (tri (tri (tri w x z) x z) x z) :=
  hw (fun w => StarTie x y z (tri x z (tri x z (tri x z w))) (tri (tri (tri w x z) x z) x z))
    (lap_x x y z) (lap_y x y z) (lap_z x y z)
    (fun u c v hu hc hv =>
      strans (estar (left_out3 (Dual.xz x y z) u c v))
        (strans (scong hu (srefl c) (srefl v))
          (strans (estar (right_in3 (Dual.zx x y z) u c v))
            (strans (scong (srefl u) hc (srefl v))
              (strans (estar (left_mid3 (Dual.xz x y z) u c v))
                (strans (scong (srefl u) (srefl c) hv) (estar (right_out3 (Dual.zx x y z) u c v))))))))

/-! ## Three steps of `xz` and three of `zx` are one lap -/

/-- three steps of a pair are the step of the tripled pair, in the positive tie -/
theorem cube {a a' : Word} (_h : Dual x y z a a') (w : Word) :
    ETie (tri (tri a a' a) (tri a' a a') w) (tri a a' (tri a a' (tri a a' w))) :=
  etrans (eN12 a a' a (tri a' a a') w)
    (etrans (eN23 a a' a (tri a' a a') w) (econg (erefl a) (erefl a') (eN23 a a' a a' w)))

theorem cube_right {a a' : Word} (_h : Dual x y z a a') (w : Word) :
    ETie (tri w (tri a' a a') (tri a a' a)) (tri (tri (tri w a' a) a' a) a' a) :=
  etrans (eN23 w a' a a' (tri a a' a))
    (eback (etrans (elift (tri w a' a) a' a a' a) (elift w a' a a' (tri a a' a))))

end

/-- three steps of the centre `xz` in front of a word are three of `zx`: `(xz)^3 w ~ (zx)^3 w` -/
theorem undo3_meet (x y z w : Word) :
    StarTie x y z (tri x z (tri x z (tri x z w))) (tri z x (tri z x (tri z x w))) :=
  strans (sF_xz_zy _)
    (strans (sbpair (sB_yx_xz z))
    (strans (spush (spush (sF_xz_yx _)))
    (spush (sbpair (sB_zy_xz z)))))

/-- and behind a word: `w (zx)^3 ~ w (xz)^3` -/
theorem odnu3_meet (x y z w : Word) :
    StarTie x y z (tri (tri (tri w z x) z x) z x) (tri (tri (tri w x z) x z) x z) :=
  strans (slift (tri w z x) z x z x)
    (strans (slift w z x z (tri x z x))
    (strans (spush (sF_xz_yx _))
    (strans (sbpair (sB_zy_xz w))
    (strans (spush (spush (sF_xz_zy _)))
    (strans (spush (spush (sB_yx_xz z)))
    (strans (sback (slift w x z x (tri z x z)))
    (sback (slift (tri w x z) x z x z))))))))

/-! ## A pair is read through the mirror inside every word -/

/-- in any relation with the meet, the congruence through the mirror and the nesting tie `N2 ~ N3` (the images of
the congruence and the centre rule under `psi`), a tie of two pairs `[a b1 w] ~ [p q1 w]` at every word gives, inside
every word, the tie of the pairs read through the mirror, `[u c [b a1 w]] ~ [u c [q p1 w]]` -/
theorem pair_reverses {x y z a a1 b b1 p p1 q q1 c0 c : Word} (R : Word → Word → Prop) (r : ∀ (s : Word), R s s)
    (m : ∀ {s p q : Word}, R s p → R s q → R p q)
    (cg : ∀ {u u' c c1 c' c1' v v' : Word}, Dual x y z c c1 → Dual x y z c' c1' → R u u' → R c c' → R v v' →
      R (tri u c1 v) (tri u' c1' v'))
    (n23 : ∀ (a b c d e : Word), R (tri a (tri b c d) e) (tri a b (tri c d e)))
    (ha : Dual x y z a a1) (hb : Dual x y z b b1) (hp : Dual x y z p p1) (hq : Dual x y z q q1)
    (hc : Dual x y z c0 c) (h : ∀ (w : Word), R (tri a b1 w) (tri p q1 w)) (u w : Word) :
    R (tri u c (tri b a1 w)) (tri u c (tri q p1 w)) :=
  m (m (cg (Dual.tri ha (Dual.symm hb) hc) (Dual.tri hp (Dual.symm hq) hc) (r u) (h c0) (r w)) (n23 u c b a1 w))
    (n23 u c q p1 w)

/-! ## With the cancellation the three legs are three -/

/-- in any relation with the cancellation of a first place and the centre in front at `(x, y, x)`, the two duals one
word, the self-dual leg is tied to that word -/
theorem duals_one {x y : Word} (R : Word → Word → Prop)
    (cn : ∀ {u u' c0 c w : Word}, Dual x y x c0 c → R (tri u c w) (tri u' c w) → R u u')
    (un : ∀ (w : Word), R (tri x x w) (tri y x w)) : R x y :=
  cn (Dual.xz x y x) (un x)

end Centre

#print axioms Centre.srefl
#print axioms Centre.smeet
#print axioms Centre.sback
#print axioms Centre.strans
#print axioms Centre.scong
#print axioms Centre.sN12
#print axioms Centre.sN23
#print axioms Centre.slift
#print axioms Centre.spush
#print axioms Centre.sbpair
#print axioms Centre.sF_xz_yx
#print axioms Centre.sF_yx_zy
#print axioms Centre.sB_xz_yx
#print axioms Centre.sB_yx_zy
#print axioms Centre.sF_xz_zy
#print axioms Centre.sF_yx_xz
#print axioms Centre.sF_zy_yx
#print axioms Centre.sF_zy_xz
#print axioms Centre.sB_xz_zy
#print axioms Centre.sB_yx_xz
#print axioms Centre.sB_zy_yx
#print axioms Centre.sB_zy_xz
#print axioms Centre.estar
#print axioms Centre.star_collapse
#print axioms Centre.atom_left
#print axioms Centre.atom_right
#print axioms Centre.meet_duals
#print axioms Centre.meet_left
#print axioms Centre.meet_right
#print axioms Centre.cross_x
#print axioms Centre.cross_z
#print axioms Centre.cross_y
#print axioms Centre.lap_of_cycle
#print axioms Centre.lap_x
#print axioms Centre.lap_z
#print axioms Centre.lap_y
#print axioms Centre.left_out
#print axioms Centre.right_in
#print axioms Centre.left_mid
#print axioms Centre.right_out
#print axioms Centre.left_out3
#print axioms Centre.right_in3
#print axioms Centre.left_mid3
#print axioms Centre.right_out3
#print axioms Centre.lap_central
#print axioms Centre.cube
#print axioms Centre.cube_right
#print axioms Centre.undo3_meet
#print axioms Centre.odnu3_meet
#print axioms Centre.pair_reverses
#print axioms Centre.duals_one
