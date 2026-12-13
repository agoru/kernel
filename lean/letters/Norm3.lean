module

prelude
public import Turn3

/-!
# The legs, the frames, and a step of the centre passing two legs

Over `Letters3`, `Centre3` and `Turn3`: `x`, `y`, `z` are any three words, the legs of a TriStar, `x` and `z` the two
duals and `y` the self-dual one; `[u c w]` is `tri u c w`, every place read alike; `StarTie x y z` is the positive tie
with the centre on its two sides. Every theorem here passes the core gate of `lean/check.sh`: it rests on none of the marks `REC`,
`NAT`, `STEP`, `MAPS`, `PAIR`, `CARRIER`, `ONESTEP` and `EMPTY`, as `lean/axioms/AuditDeep.lean` defines them.

**What is proved here.**
- `Leg`, `Leg.written`, `cross_leg`: the legs as a generated predicate, each written from the legs; the centre crosses
  each leg into its turn.
- `Fr`: a frame is a leg, its turn, the turn of its turn and the duals of the three; the three frames (`Fr.one`,
  `Fr.two`, `Fr.three`), the frame of the next leg (`Fr.rot`), the cases on a leg (`Fr.cases`, `Fr.dcases`);
  `Fr.left`, `Fr.right`: a leg and its turn write the centre, in front of a word and behind it.
- `pass_step`, `pass`: a step of the centre passes two legs, `[[w x z] b a] ~ [[w b1 a1] x z]`, each leg moved by one
  step of the turn. Only legs are turned, never a chain.

**What is not here.** The normal form at every count builds a word one act at a time, a least predicate classed
`ONESTEP`; it is in `lean/steps/NF3FormSteps.lean`, outside the kernel folders. That two normal words are tied only
when they are one word is a statement about a model, never a theorem.

Under `prelude`: no inductive type, no recursor, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Centre

open Word

/-! ## The legs -/

/-- one of the three legs -/
def Leg (x y z a : Word) : Prop := ∀ (Q : Word → Prop), Q x → Q y → Q z → Q a

theorem Leg.x (x y z : Word) : Leg x y z x := fun _ h _ _ => h

theorem Leg.y (x y z : Word) : Leg x y z y := fun _ _ h _ => h

theorem Leg.z (x y z : Word) : Leg x y z z := fun _ _ _ h => h

theorem Leg.written {x y z a : Word} (h : Leg x y z a) : Written x y z a :=
  h (Written x y z) (Written.left x y z) (Written.mid x y z) (Written.right x y z)

/-- the centre crosses a leg into a leg -/
theorem cross_leg {x y z a : Word} (h : Leg x y z a) :
    ∀ (S : Prop), (∀ (a1 : Word), Leg x y z a1 → StarTie x y z (tri x z a) (tri a1 x z) → S) → S :=
  h (fun a => ∀ (S : Prop), (∀ (a1 : Word), Leg x y z a1 → StarTie x y z (tri x z a) (tri a1 x z) → S) → S)
    (fun _ k => k z (Leg.z x y z) (cross_x x y z))
    (fun _ k => k x (Leg.x x y z) (cross_y x y z))
    (fun _ k => k y (Leg.y x y z) (cross_z x y z))

/-! ## The frames -/

/-- a frame: a leg `p`, its turn `q`, the turn `r` of its turn, and the duals of the three -/
def Fr (x y z p q r p' q' r' : Word) : Prop :=
  ∀ (F : Word → Word → Word → Word → Word → Word → Prop),
    F x z y z x y → F z y x x y z → F y x z y z x → F p q r p' q' r'

theorem Fr.one (x y z : Word) : Fr x y z x z y z x y := fun _ h _ _ => h

theorem Fr.two (x y z : Word) : Fr x y z z y x x y z := fun _ _ h _ => h

theorem Fr.three (x y z : Word) : Fr x y z y x z y z x := fun _ _ _ h => h

/-- the frame of the next leg -/
theorem Fr.rot {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') : Fr x y z q r p q' r' p' :=
  h (fun p q r p' q' r' => Fr x y z q r p q' r' p') (Fr.two x y z) (Fr.three x y z) (Fr.one x y z)

theorem Fr.leg {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') : Leg x y z p :=
  h (fun p _ _ _ _ _ => Leg x y z p) (Leg.x x y z) (Leg.z x y z) (Leg.y x y z)

theorem Fr.dual {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') : Leg x y z p' :=
  h (fun _ _ _ p' _ _ => Leg x y z p') (Leg.z x y z) (Leg.x x y z) (Leg.y x y z)

/-- a leg is one of the three legs of a frame -/
theorem Fr.cases {x y z p q r p' q' r' a : Word} (h : Fr x y z p q r p' q' r') (la : Leg x y z a) :
    ∀ (Q : Word → Prop), Q p → Q q → Q r → Q a :=
  h (fun p q r _ _ _ => ∀ (Q : Word → Prop), Q p → Q q → Q r → Q a)
    (fun Q hx hz hy => la Q hx hy hz) (fun Q hz hy hx => la Q hx hy hz) (fun Q hy hx hz => la Q hx hy hz)

/-- a leg is one of the three duals of a frame -/
theorem Fr.dcases {x y z p q r p' q' r' b : Word} (h : Fr x y z p q r p' q' r') (lb : Leg x y z b) :
    ∀ (Q : Word → Prop), Q p' → Q q' → Q r' → Q b :=
  h (fun _ _ _ p' q' r' => ∀ (Q : Word → Prop), Q p' → Q q' → Q r' → Q b)
    (fun Q hz hx hy => lb Q hx hy hz) (fun Q hx hy hz => lb Q hx hy hz) (fun Q hy hz hx => lb Q hx hy hz)

/-- a leg and its turn write the centre in front of a word -/
theorem Fr.left {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') :
    ∀ (w : Word), StarTie x y z (tri p q w) (tri x z w) :=
  h (fun p q _ _ _ _ => ∀ (w : Word), StarTie x y z (tri p q w) (tri x z w))
    (fun w => srefl (tri x z w)) sF_zy_xz sF_yx_xz

/-- a leg and its turn write the centre behind a word -/
theorem Fr.right {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') :
    ∀ (w : Word), StarTie x y z (tri w p q) (tri w x z) :=
  h (fun p q _ _ _ _ => ∀ (w : Word), StarTie x y z (tri w p q) (tri w x z))
    (fun w => srefl (tri w x z)) sB_zy_xz sB_yx_xz

/-! ## A step of the centre passes two legs -/

theorem pass_step {x y z b a a1 s t : Word} (hr : ∀ (w : Word), StarTie x y z (tri w x z) (tri w s t))
    (hl : ∀ (v : Word), StarTie x y z (tri t b v) (tri x z v)) (cr : StarTie x y z (tri x z a) (tri a1 x z))
    (w : Word) : StarTie x y z (tri (tri w x z) b a) (tri (tri w s a1) x z) :=
  strans (scong (hr w) (srefl b) (srefl a))
    (strans (slift w s t b a)
      (strans (scong (srefl w) (srefl s) (strans (hl a) cr)) (sback (slift w s a1 x z))))

/-- a step of the centre passes two legs, each moved by one step of the turn -/
theorem pass {x y z b a : Word} (lb : Leg x y z b) (la : Leg x y z a) :
    ∀ (S : Prop), (∀ (b1 a1 : Word), Leg x y z b1 → Leg x y z a1 →
      (∀ (w : Word), StarTie x y z (tri (tri w x z) b a) (tri (tri w b1 a1) x z)) → S) → S :=
  fun S k => cross_leg la S (fun a1 la1 cr =>
    lb (fun b => (∀ (b1 : Word), Leg x y z b1 →
          (∀ (w : Word), StarTie x y z (tri (tri w x z) b a) (tri (tri w b1 a1) x z)) → S) → S)
      (fun k' => k' z (Leg.z x y z) (pass_step sB_xz_zy sF_yx_xz cr))
      (fun k' => k' x (Leg.x x y z) (pass_step (fun w => srefl (tri w x z)) sF_zy_xz cr))
      (fun k' => k' y (Leg.y x y z) (pass_step sB_xz_yx (fun v => srefl (tri x z v)) cr))
      (fun b1 lb1 h => k b1 a1 lb1 la1 h))

end Centre

#print axioms Centre.Leg.x
#print axioms Centre.Leg.y
#print axioms Centre.Leg.z
#print axioms Centre.Leg.written
#print axioms Centre.cross_leg
#print axioms Centre.Fr.one
#print axioms Centre.Fr.two
#print axioms Centre.Fr.three
#print axioms Centre.Fr.rot
#print axioms Centre.Fr.leg
#print axioms Centre.Fr.dual
#print axioms Centre.Fr.cases
#print axioms Centre.Fr.dcases
#print axioms Centre.Fr.left
#print axioms Centre.Fr.right
#print axioms Centre.pass_step
#print axioms Centre.pass