module

prelude
public import Turn3

/-!
# The loads, the frames, and a step of the centre passing two loads

Over `Letters3`, `Centre3` and `Turn3`: `x`, `y`, `z` are any three words, the loads of a TriStar, `x` and `z` the two
duals and `y` the self-dual one; `[u c w]` is `tri u c w`, every place read alike; `StarTie x y z` is the positive tie
with the centre on its two sides.
**What is proved here.**
- `Load`, `Load.written`, `cross_load`: the loads as a generated predicate, each written from the loads; the centre crosses
  each load into its turn.
- `Fr`: a frame is a load, its turn, the turn of its turn and the duals of the three; the three frames (`Fr.one`,
  `Fr.two`, `Fr.three`), the frame of the next load (`Fr.rot`), the cases on a load (`Fr.cases`, `Fr.dcases`);
  `Fr.left`, `Fr.right`: a load and its turn write the centre, in front of a word and behind it.
- `pass_step`, `pass`: a step of the centre passes two loads, `[[w x z] b a] ~ [[w b1 a1] x z]`, each load moved by one
  step of the turn. Only loads are turned, never a chain.

**What is not here.** The normal form at every count builds a word one act at a time, a least predicate whose induction goes one step at a time; it is not in this tree. That two normal words are tied only
when they are one word is a statement about a model, never a theorem.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Centre

open Word

/-! ## The loads -/

/-- one of the three loads -/
def Load (x y z a : Word) : Prop := ∀ (Q : Word → Prop), Q x → Q y → Q z → Q a

theorem Load.x (x y z : Word) : Load x y z x := fun _ h _ _ => h

theorem Load.y (x y z : Word) : Load x y z y := fun _ _ h _ => h

theorem Load.z (x y z : Word) : Load x y z z := fun _ _ _ h => h

theorem Load.written {x y z a : Word} (h : Load x y z a) : Written x y z a :=
  h (Written x y z) (Written.left x y z) (Written.mid x y z) (Written.right x y z)

/-- the centre crosses a load into a load -/
theorem cross_load {x y z a : Word} (h : Load x y z a) :
    ∀ (S : Prop), (∀ (a1 : Word), Load x y z a1 → StarTie x y z (tri x z a) (tri a1 x z) → S) → S :=
  h (fun a => ∀ (S : Prop), (∀ (a1 : Word), Load x y z a1 → StarTie x y z (tri x z a) (tri a1 x z) → S) → S)
    (fun _ k => k z (Load.z x y z) (cross_x x y z))
    (fun _ k => k x (Load.x x y z) (cross_y x y z))
    (fun _ k => k y (Load.y x y z) (cross_z x y z))

/-! ## The frames -/

/-- a frame: a load `p`, its turn `q`, the turn `r` of its turn, and the duals of the three -/
def Fr (x y z p q r p' q' r' : Word) : Prop :=
  ∀ (F : Word → Word → Word → Word → Word → Word → Prop),
    F x z y z x y → F z y x x y z → F y x z y z x → F p q r p' q' r'

theorem Fr.one (x y z : Word) : Fr x y z x z y z x y := fun _ h _ _ => h

theorem Fr.two (x y z : Word) : Fr x y z z y x x y z := fun _ _ h _ => h

theorem Fr.three (x y z : Word) : Fr x y z y x z y z x := fun _ _ _ h => h

/-- the frame of the next load -/
theorem Fr.rot {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') : Fr x y z q r p q' r' p' :=
  h (fun p q r p' q' r' => Fr x y z q r p q' r' p') (Fr.two x y z) (Fr.three x y z) (Fr.one x y z)

theorem Fr.load {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') : Load x y z p :=
  h (fun p _ _ _ _ _ => Load x y z p) (Load.x x y z) (Load.z x y z) (Load.y x y z)

theorem Fr.dual {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') : Load x y z p' :=
  h (fun _ _ _ p' _ _ => Load x y z p') (Load.z x y z) (Load.x x y z) (Load.y x y z)

/-- a load is one of the three loads of a frame -/
theorem Fr.cases {x y z p q r p' q' r' a : Word} (h : Fr x y z p q r p' q' r') (la : Load x y z a) :
    ∀ (Q : Word → Prop), Q p → Q q → Q r → Q a :=
  h (fun p q r _ _ _ => ∀ (Q : Word → Prop), Q p → Q q → Q r → Q a)
    (fun Q hx hz hy => la Q hx hy hz) (fun Q hz hy hx => la Q hx hy hz) (fun Q hy hx hz => la Q hx hy hz)

/-- a load is one of the three duals of a frame -/
theorem Fr.dcases {x y z p q r p' q' r' b : Word} (h : Fr x y z p q r p' q' r') (lb : Load x y z b) :
    ∀ (Q : Word → Prop), Q p' → Q q' → Q r' → Q b :=
  h (fun _ _ _ p' q' r' => ∀ (Q : Word → Prop), Q p' → Q q' → Q r' → Q b)
    (fun Q hz hx hy => lb Q hx hy hz) (fun Q hx hy hz => lb Q hx hy hz) (fun Q hy hz hx => lb Q hx hy hz)

/-- a load and its turn write the centre in front of a word -/
theorem Fr.left {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') :
    ∀ (w : Word), StarTie x y z (tri p q w) (tri x z w) :=
  h (fun p q _ _ _ _ => ∀ (w : Word), StarTie x y z (tri p q w) (tri x z w))
    (fun w => srefl (tri x z w)) sF_zy_xz sF_yx_xz

/-- a load and its turn write the centre behind a word -/
theorem Fr.right {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') :
    ∀ (w : Word), StarTie x y z (tri w p q) (tri w x z) :=
  h (fun p q _ _ _ _ => ∀ (w : Word), StarTie x y z (tri w p q) (tri w x z))
    (fun w => srefl (tri w x z)) sB_zy_xz sB_yx_xz

/-! ## A step of the centre passes two loads -/

theorem pass_step {x y z b a a1 s t : Word} (hr : ∀ (w : Word), StarTie x y z (tri w x z) (tri w s t))
    (hl : ∀ (v : Word), StarTie x y z (tri t b v) (tri x z v)) (cr : StarTie x y z (tri x z a) (tri a1 x z))
    (w : Word) : StarTie x y z (tri (tri w x z) b a) (tri (tri w s a1) x z) :=
  strans (scong (hr w) (srefl b) (srefl a))
    (strans (slift w s t b a)
      (strans (scong (srefl w) (srefl s) (strans (hl a) cr)) (sback (slift w s a1 x z))))

/-- a step of the centre passes two loads, each moved by one step of the turn -/
theorem pass {x y z b a : Word} (lb : Load x y z b) (la : Load x y z a) :
    ∀ (S : Prop), (∀ (b1 a1 : Word), Load x y z b1 → Load x y z a1 →
      (∀ (w : Word), StarTie x y z (tri (tri w x z) b a) (tri (tri w b1 a1) x z)) → S) → S :=
  fun S k => cross_load la S (fun a1 la1 cr =>
    lb (fun b => (∀ (b1 : Word), Load x y z b1 →
          (∀ (w : Word), StarTie x y z (tri (tri w x z) b a) (tri (tri w b1 a1) x z)) → S) → S)
      (fun k' => k' z (Load.z x y z) (pass_step sB_xz_zy sF_yx_xz cr))
      (fun k' => k' x (Load.x x y z) (pass_step (fun w => srefl (tri w x z)) sF_zy_xz cr))
      (fun k' => k' y (Load.y x y z) (pass_step sB_xz_yx (fun v => srefl (tri x z v)) cr))
      (fun b1 lb1 h => k b1 a1 lb1 la1 h))

end Centre

#print axioms Centre.Load.x
#print axioms Centre.Load.y
#print axioms Centre.Load.z
#print axioms Centre.Load.written
#print axioms Centre.cross_load
#print axioms Centre.Fr.one
#print axioms Centre.Fr.two
#print axioms Centre.Fr.three
#print axioms Centre.Fr.rot
#print axioms Centre.Fr.load
#print axioms Centre.Fr.dual
#print axioms Centre.Fr.cases
#print axioms Centre.Fr.dcases
#print axioms Centre.Fr.left
#print axioms Centre.Fr.right
#print axioms Centre.pass_step
#print axioms Centre.pass