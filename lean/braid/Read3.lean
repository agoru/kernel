module

prelude
public import Norm3

/-!
# Reading back the two steps of the centre: the pairs, a word between two centres, the moves

Over `Letters3`, `Centre3`, `Turn3` and `Norm3`: `x`, `y`, `z` are any three words, the loads of a TriStar, `x` and `z`
the two duals and `y` the self-dual one; `[u c w]` is `tri u c w`, every place read alike; `StarTie x y z` is the
positive tie with the centre on its two sides.

**The tie that reads back.** `RTie x y z` is `StarTie x y z` with two more rules, each with one premise:

    [x z u] ~ [x z u']  gives  u ~ u'          the centre in front of a word is read back
    [u x z] ~ [u' x z]  gives  u ~ u'          the centre behind a word is read back

No rule ties a word to a shorter one.

The places of the act
are read back here at the loads; at every context written from the loads the reading would take a context one act at a
time, a least predicate whose induction goes one step at a time, and it is not stated.

**What is proved here.**
- `LCan`, `FCan`, `MCan` with `lcan_loads`, `fcan_loads`, `mcan_loads`, `fmid`, `mfront`: the contexts in which the last,
  the first and the middle place are read back, at the loads.
- `front_pair`, `back_pair`: two loads in front of a word, completed by two loads in front, are two steps of the centre
  in front; two loads behind a word, completed by two loads behind, are two steps behind.
- `mid_twice`: a word in a middle place between a load with its turn before it and a load with its turn after it is the
  word between one step of the centre in front and one behind, `[p [q c p2] q2] ~ [x z [c x z]]`: the nesting tie
  and the centre on its two sides.
- `twice_neutral` and `pad_reads`, whose hypotheses tie a word to a shorter one, are not in this tree.
- `mtie_rtie`, `rtie_mtie`: `MTie x y z` is the positive tie that keeps two moves both ways. The move in front
  (`LeftM`) takes `[x z w]`, `[y x w]` and `[z y w]` to `w`; the move behind (`RightM`) takes `[w x z]`, `[w y x]` and
  `[w z y]` to `w`. A move is kept forwards when tied words are taken to tied words, and backwards when words taken to
  tied words are tied. `MTie` and `RTie` are one relation: the centre tie is the moves kept backwards, the two rules
  above are the moves kept forwards, each by the definition of the moves.
- `meet_keeps`: a relation with the meet keeps itself forwards, read as a move. `rtie_left_fw`, `rtie_right_fw`: the
  tie that reads back keeps the two moves forwards (the steps of `mtie_rtie`). `rtie_reads_yx` and `mtie_reads_zy`: the
  pair `y x` (`z y`) in front is read back through the move in front, by `rtie_left_fw` for `RTie` and by the clause
  of `MTie` that keeps that move forwards; they read back nothing beyond `lcan_loads` at `(y, x)` and `(z, y)`. The schema at any relation that keeps a move forwards,
  `move_reads` and `move_reads_behind`, is not in this tree: its motive is closed one step at a time.

`mcan_loads` is stated in the form its proof gives. Read through the mirror of the middle place, it would tie the
mirrors of the middle words, and to pass from a tie of two words to the tie of their mirrors needs the letters
apart.

What is not here: that the least relation with the rules of `StarTie` reads back. It is a statement about that
relation and no theorem of its rules (a relation with the rules of `StarTie` need not read back, in a model).

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Centre

open Word

/-! ## The tie that reads back -/

/-- the tie of the TriStar `(x, y, z)` with the two steps of the centre read back -/
def RTie (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (a : Word), R a a) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v')) →
    (∀ (a b c d e : Word), R (tri (tri a b c) d e) (tri a (tri b c d) e)) →
    (∀ (a b c d e : Word), R (tri a (tri b c d) e) (tri a b (tri c d e))) →
    (∀ (w : Word), R (tri x z w) (tri y x w)) →
    (∀ (w : Word), R (tri y x w) (tri z y w)) →
    (∀ (w : Word), R (tri w x z) (tri w y x)) →
    (∀ (w : Word), R (tri w y x) (tri w z y)) →
    (∀ {u u' : Word}, R (tri x z u) (tri x z u') → R u u') →
    (∀ {u u' : Word}, R (tri u x z) (tri u' x z) → R u u') →
    R u v

theorem rrefl {x y z : Word} (a : Word) : RTie x y z a a := fun _ r _ _ _ _ _ _ _ _ _ _ => r a

theorem rmeet {x y z s a c : Word} (h : RTie x y z s a) (k : RTie x y z s c) : RTie x y z a c :=
  fun R r m cg n1 n2 l1 l2 r1 r2 ul ur =>
    m (h R r m cg n1 n2 l1 l2 r1 r2 ul ur) (k R r m cg n1 n2 l1 l2 r1 r2 ul ur)

theorem rback {x y z a b : Word} (h : RTie x y z a b) : RTie x y z b a := rmeet h (rrefl a)

theorem rtrans {x y z a b c : Word} (h : RTie x y z a b) (k : RTie x y z b c) : RTie x y z a c :=
  rmeet (rback h) k

theorem rcong {x y z u u' c c' v v' : Word} (hu : RTie x y z u u') (hc : RTie x y z c c')
    (hv : RTie x y z v v') : RTie x y z (tri u c v) (tri u' c' v') :=
  fun R r m cg n1 n2 l1 l2 r1 r2 ul ur =>
    cg (hu R r m cg n1 n2 l1 l2 r1 r2 ul ur) (hc R r m cg n1 n2 l1 l2 r1 r2 ul ur)
      (hv R r m cg n1 n2 l1 l2 r1 r2 ul ur)

/-- the tie of the TriStar is inside the tie that reads back -/
theorem rstar {x y z u v : Word} (h : StarTie x y z u v) : RTie x y z u v :=
  fun R r m cg n1 n2 l1 l2 r1 r2 _ _ => h R r m cg n1 n2 l1 l2 r1 r2

/-- the positive tie is inside it -/
theorem ret {x y z u v : Word} (h : ETie u v) : RTie x y z u v := rstar (estar h)

/-- the centre in front of a word is read back -/
theorem read_front {x y z u u' : Word} (h : RTie x y z (tri x z u) (tri x z u')) : RTie x y z u u' :=
  fun R r m cg n1 n2 l1 l2 r1 r2 ul ur => ul (h R r m cg n1 n2 l1 l2 r1 r2 ul ur)

/-- the centre behind a word is read back -/
theorem read_behind {x y z u u' : Word} (h : RTie x y z (tri u x z) (tri u' x z)) : RTie x y z u u' :=
  fun R r m cg n1 n2 l1 l2 r1 r2 ul ur => ur (h R r m cg n1 n2 l1 l2 r1 r2 ul ur)

/-! ## The frames of a load -/

/-- the centre crosses the load of a frame into its turn -/
theorem Fr.cross {x y z p q r p' q' r' : Word} (h : Fr x y z p q r p' q' r') :
    StarTie x y z (tri x z p) (tri q x z) :=
  h (fun p q _ _ _ _ => StarTie x y z (tri x z p) (tri q x z)) (cross_x x y z) (cross_z x y z) (cross_y x y z)

/-- a load is the first load of a frame -/
theorem Load.as_p {x y z s : Word} (h : Load x y z s) :
    ∀ (S : Prop), (∀ (q r p' q' r' : Word), Fr x y z s q r p' q' r' → S) → S :=
  h (fun s => ∀ (S : Prop), (∀ (q r p' q' r' : Word), Fr x y z s q r p' q' r' → S) → S)
    (fun _ k => k z y z x y (Fr.one x y z))
    (fun _ k => k x z y z x (Fr.three x y z))
    (fun _ k => k y x x y z (Fr.two x y z))

/-- a load is the turn of the first load of a frame -/
theorem Load.as_q {x y z s : Word} (h : Load x y z s) :
    ∀ (S : Prop), (∀ (p r p' q' r' : Word), Fr x y z p s r p' q' r' → S) → S :=
  h (fun s => ∀ (S : Prop), (∀ (p r p' q' r' : Word), Fr x y z p s r p' q' r' → S) → S)
    (fun _ k => k y z y z x (Fr.three x y z))
    (fun _ k => k z x x y z (Fr.two x y z))
    (fun _ k => k x y z x y (Fr.one x y z))

/-- a load is the dual of the first load of a frame -/
theorem Load.as_p' {x y z t : Word} (h : Load x y z t) :
    ∀ (S : Prop), (∀ (p q r q' r' : Word), Fr x y z p q r t q' r' → S) → S :=
  h (fun t => ∀ (S : Prop), (∀ (p q r q' r' : Word), Fr x y z p q r t q' r' → S) → S)
    (fun _ k => k z y x y z (Fr.two x y z))
    (fun _ k => k y x z z x (Fr.three x y z))
    (fun _ k => k x z y x y (Fr.one x y z))

/-- a load is the dual of the turn of the first load of a frame -/
theorem Load.as_q' {x y z t : Word} (h : Load x y z t) :
    ∀ (S : Prop), (∀ (p q r p' r' : Word), Fr x y z p q r p' t r' → S) → S :=
  h (fun t => ∀ (S : Prop), (∀ (p q r p' r' : Word), Fr x y z p q r p' t r' → S) → S)
    (fun _ k => k x z y z y (Fr.one x y z))
    (fun _ k => k z y x x z (Fr.two x y z))
    (fun _ k => k y x z y x (Fr.three x y z))

/-! ## Two loads completed to two steps of the centre -/

/-- two loads `s`, `q` in front of a word, with two loads put in front of them, are two steps of the centre in front;
`s` is the turn of `a` and `q` the turn of `p` -/
theorem front_pair {x y z a s r a' s' r' p q r2 p' q' r2' : Word} (f1 : Fr x y z a s r a' s' r')
    (f2 : Fr x y z p q r2 p' q' r2') (w : Word) :
    StarTie x y z (tri q a (tri s q w)) (tri x z (tri x z w)) :=
  strans (sback (slift q a s q w))
    (strans (scong (strans (Fr.right f1 q) (sback (Fr.cross f2))) (srefl q) (srefl w))
      (strans (slift x z p q w) (spush (Fr.left f2 w))))

/-- two loads `p`, `s` behind a word, with two loads put behind them, are two steps of the centre behind; `q1` is the
turn of `s` and `q` the turn of `p` -/
theorem back_pair {x y z s q1 r s' q1' r' p q r2 p' q' r2' : Word} (g1 : Fr x y z s q1 r s' q1' r')
    (g2 : Fr x y z p q r2 p' q' r2') (u : Word) :
    StarTie x y z (tri (tri u p s) q1 p) (tri (tri u x z) x z) :=
  strans (slift u p s q1 p)
    (strans (spush (strans (Fr.left g1 p) (Fr.cross g2)))
      (strans (sback (slift u p q x z)) (scong (Fr.right g2 u) (srefl x) (srefl z))))

/-- a word in a middle place, between a load with its turn before it and a load with its turn after it, is the word
between one step of the centre in front and one behind -/
theorem mid_twice {x y z p q r p' q' r' p2 q2 r2 p2' q2' r2' : Word} (f : Fr x y z p q r p' q' r')
    (g : Fr x y z p2 q2 r2 p2' q2' r2') (c : Word) :
    StarTie x y z (tri p (tri q c p2) q2) (tri x z (tri c x z)) :=
  strans (sN23 p q c p2 q2) (strans (Fr.left f (tri c p2 q2)) (spush (Fr.right g c)))

/-! ## The last place is read back -/

/-- the pair `(u, c)` in front of a word is read through -/
def LCan (x y z u c : Word) : Prop :=
  ∀ (w w' : Word), RTie x y z (tri u c w) (tri u c w') → RTie x y z w w'

theorem lcan_loads {x y z s t : Word} (ls : Load x y z s) (lt : Load x y z t) : LCan x y z s t :=
  fun w w' h =>
    Load.as_q ls (RTie x y z w w') (fun a _ _ _ _ f1 =>
      Load.as_q lt (RTie x y z w w') (fun _ _ _ _ _ f2 =>
        read_front (read_front
          (rtrans (rback (rstar (front_pair f1 f2 w)))
            (rtrans (rcong (rrefl t) (rrefl a) h) (rstar (front_pair f1 f2 w')))))))

/-! ## The first place is read back -/

/-- the pair `(c, w)` behind a word is read through -/
def FCan (x y z c w : Word) : Prop :=
  ∀ (u u' : Word), RTie x y z (tri u c w) (tri u' c w) → RTie x y z u u'

theorem fcan_loads {x y z t s : Word} (lt : Load x y z t) (ls : Load x y z s) : FCan x y z t s :=
  fun u u' h =>
    Load.as_p ls (RTie x y z u u') (fun q1 _ _ _ _ g1 =>
      Load.as_p lt (RTie x y z u u') (fun _ _ _ _ _ g2 =>
        read_behind (read_behind
          (rtrans (rback (rstar (back_pair g1 g2 u)))
            (rtrans (rcong h (rrefl q1) (rrefl t)) (rstar (back_pair g1 g2 u')))))))

/-- a triplet in the middle place before a word: its first two places pass behind the first place -/
theorem fmid (u k d e s : Word) : ETie (tri u (tri e d k) s) (tri (tri u e d) k s) := eback (eN12 u e d k s)

/-! ## The middle place is read back -/

/-- the words `u` and `w` around a middle place are read through -/
def MCan (x y z u w : Word) : Prop :=
  ∀ (c c' : Word), RTie x y z (tri u c w) (tri u c' w) → RTie x y z c c'

theorem mcan_loads {x y z a b : Word} (la : Load x y z a) (lb : Load x y z b) : MCan x y z a b :=
  fun c c' h =>
    Load.as_q la (RTie x y z c c') (fun p _ _ _ _ f =>
      Load.as_p lb (RTie x y z c c') (fun q2 _ _ _ _ g =>
        read_behind (read_front
          (rtrans (rback (rstar (mid_twice f g c)))
            (rtrans (rcong (rrefl p) h (rrefl q2)) (rstar (mid_twice f g c')))))))

/-- a triplet in the first place: its last two places pass into the middle place, in front of the middle word -/
theorem mfront (k a b c s : Word) : ETie (tri (tri k a b) c s) (tri k (tri a b c) s) := eN12 k a b c s

/-! ## The two moves, kept both ways -/

/-- the move in front: a word that begins with a writing of the centre, and the word it is taken to -/
def LeftM (x y z p w : Word) : Prop :=
  ∀ (M : Word → Word → Prop), (∀ (v : Word), M (tri x z v) v) → (∀ (v : Word), M (tri y x v) v) →
    (∀ (v : Word), M (tri z y v) v) → M p w

/-- the move behind: a word that ends with a writing of the centre, and the word it is taken to -/
def RightM (x y z p w : Word) : Prop :=
  ∀ (M : Word → Word → Prop), (∀ (v : Word), M (tri v x z) v) → (∀ (v : Word), M (tri v y x) v) →
    (∀ (v : Word), M (tri v z y) v) → M p w

theorem LeftM.one (x y z w : Word) : LeftM x y z (tri x z w) w := fun _ h _ _ => h w

theorem LeftM.two (x y z w : Word) : LeftM x y z (tri y x w) w := fun _ _ h _ => h w

theorem LeftM.three (x y z w : Word) : LeftM x y z (tri z y w) w := fun _ _ _ h => h w

theorem RightM.one (x y z w : Word) : RightM x y z (tri w x z) w := fun _ h _ _ => h w

theorem RightM.two (x y z w : Word) : RightM x y z (tri w y x) w := fun _ _ h _ => h w

theorem RightM.three (x y z w : Word) : RightM x y z (tri w z y) w := fun _ _ _ h => h w

/-- a word that the move in front takes to `w` is tied to the step of the centre in front of `w` -/
theorem left_step {x y z p w : Word} (h : LeftM x y z p w) : StarTie x y z p (tri x z w) :=
  h (fun p w => StarTie x y z p (tri x z w)) (fun v => srefl (tri x z v)) sF_yx_xz sF_zy_xz

/-- a word that the move behind takes to `w` is tied to the step of the centre behind `w` -/
theorem right_step {x y z p w : Word} (h : RightM x y z p w) : StarTie x y z p (tri w x z) :=
  h (fun p w => StarTie x y z p (tri w x z)) (fun v => srefl (tri v x z)) sB_yx_xz sB_zy_xz

/-- the positive tie that keeps the two moves of the centre, forwards and backwards -/
def MTie (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (a : Word), R a a) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v')) →
    (∀ (a b c d e : Word), R (tri (tri a b c) d e) (tri a (tri b c d) e)) →
    (∀ (a b c d e : Word), R (tri a (tri b c d) e) (tri a b (tri c d e))) →
    (∀ {p p' w w' : Word}, LeftM x y z p w → LeftM x y z p' w' → R p p' → R w w') →
    (∀ {p p' w w' : Word}, LeftM x y z p w → LeftM x y z p' w' → R w w' → R p p') →
    (∀ {p p' w w' : Word}, RightM x y z p w → RightM x y z p' w' → R p p' → R w w') →
    (∀ {p p' w w' : Word}, RightM x y z p w → RightM x y z p' w' → R w w' → R p p') →
    R u v

theorem mrefl {x y z : Word} (a : Word) : MTie x y z a a := fun _ r _ _ _ _ _ _ _ _ => r a

theorem mmeet {x y z s a c : Word} (h : MTie x y z s a) (k : MTie x y z s c) : MTie x y z a c :=
  fun R r m cg n1 n2 uf ub df db => m (h R r m cg n1 n2 uf ub df db) (k R r m cg n1 n2 uf ub df db)

/-- the tie that keeps the two moves is inside the tie that reads back -/
theorem mtie_rtie {x y z u v : Word} (h : MTie x y z u v) : RTie x y z u v :=
  h (RTie x y z) rrefl rmeet rcong
    (fun a b c d e => ret (eN12 a b c d e))
    (fun a b c d e => ret (eN23 a b c d e))
    (fun hp hp' k => read_front (rtrans (rback (rstar (left_step hp))) (rtrans k (rstar (left_step hp')))))
    (fun hp hp' k =>
      rtrans (rstar (left_step hp)) (rtrans (rcong (rrefl x) (rrefl z) k) (rback (rstar (left_step hp')))))
    (fun hp hp' k => read_behind (rtrans (rback (rstar (right_step hp))) (rtrans k (rstar (right_step hp')))))
    (fun hp hp' k =>
      rtrans (rstar (right_step hp)) (rtrans (rcong k (rrefl x) (rrefl z)) (rback (rstar (right_step hp')))))

/-- the tie that reads back is inside the tie that keeps the two moves -/
theorem rtie_mtie {x y z u v : Word} (h : RTie x y z u v) : MTie x y z u v :=
  h (MTie x y z) mrefl mmeet
    (fun hu hc hv => fun R r m cg n1 n2 uf ub df db =>
      cg (hu R r m cg n1 n2 uf ub df db) (hc R r m cg n1 n2 uf ub df db) (hv R r m cg n1 n2 uf ub df db))
    (fun a b c d e => fun _ _ _ _ n1 _ _ _ _ _ => n1 a b c d e)
    (fun a b c d e => fun _ _ _ _ _ n2 _ _ _ _ => n2 a b c d e)
    (fun w => fun _ r _ _ _ _ _ ub _ _ => ub (LeftM.one x y z w) (LeftM.two x y z w) (r w))
    (fun w => fun _ r _ _ _ _ _ ub _ _ => ub (LeftM.two x y z w) (LeftM.three x y z w) (r w))
    (fun w => fun _ r _ _ _ _ _ _ _ db => db (RightM.one x y z w) (RightM.two x y z w) (r w))
    (fun w => fun _ r _ _ _ _ _ _ _ db => db (RightM.two x y z w) (RightM.three x y z w) (r w))
    (fun k => fun R r m cg n1 n2 uf ub df db =>
      uf (LeftM.one x y z _) (LeftM.one x y z _) (k R r m cg n1 n2 uf ub df db))
    (fun k => fun R r m cg n1 n2 uf ub df db =>
      df (RightM.one x y z _) (RightM.one x y z _) (k R r m cg n1 n2 uf ub df db))

/-! ## A pair that a move takes off is read back -/

/-- a relation with the meet keeps itself forwards: read as a move, a tie is kept forwards -/
theorem meet_keeps {R : Word → Word → Prop} (m : ∀ {s a c : Word}, R s a → R s c → R a c) {p p' w w' : Word}
    (hp : R p w) (hp' : R p' w') (k : R p p') : R w w' :=
  m (m k hp) hp'

/-- the tie that reads back keeps the move in front forwards -/
theorem rtie_left_fw {x y z p p' w w' : Word} (hp : LeftM x y z p w) (hp' : LeftM x y z p' w')
    (k : RTie x y z p p') : RTie x y z w w' :=
  read_front (rtrans (rback (rstar (left_step hp))) (rtrans k (rstar (left_step hp'))))

/-- the tie that reads back keeps the move behind forwards -/
theorem rtie_right_fw {x y z p p' w w' : Word} (hp : RightM x y z p w) (hp' : RightM x y z p' w')
    (k : RTie x y z p p') : RTie x y z w w' :=
  read_behind (rtrans (rback (rstar (right_step hp))) (rtrans k (rstar (right_step hp'))))

/-- the pair `y x` in front is read back by the tie that reads back, through the move in front -/
theorem rtie_reads_yx {x y z u u' : Word} (h : RTie x y z (tri y x u) (tri y x u')) : RTie x y z u u' :=
  rtie_left_fw (LeftM.two x y z u) (LeftM.two x y z u') h

/-- the pair `z y` in front is read back by the tie that keeps the two moves, through the move in front -/
theorem mtie_reads_zy {x y z u u' : Word} (h : MTie x y z (tri z y u) (tri z y u')) : MTie x y z u u' :=
  fun R r m cg n1 n2 uf ub df db => uf (LeftM.three x y z u) (LeftM.three x y z u') (h R r m cg n1 n2 uf ub df db)

end Centre

#print axioms Centre.rrefl
#print axioms Centre.rmeet
#print axioms Centre.rback
#print axioms Centre.rtrans
#print axioms Centre.rcong
#print axioms Centre.rstar
#print axioms Centre.ret
#print axioms Centre.read_front
#print axioms Centre.read_behind
#print axioms Centre.Fr.cross
#print axioms Centre.Load.as_p
#print axioms Centre.Load.as_q
#print axioms Centre.Load.as_p'
#print axioms Centre.Load.as_q'
#print axioms Centre.front_pair
#print axioms Centre.back_pair
#print axioms Centre.mid_twice
#print axioms Centre.lcan_loads
#print axioms Centre.fcan_loads
#print axioms Centre.fmid
#print axioms Centre.mcan_loads
#print axioms Centre.mfront
#print axioms Centre.LeftM.one
#print axioms Centre.LeftM.two
#print axioms Centre.LeftM.three
#print axioms Centre.RightM.one
#print axioms Centre.RightM.two
#print axioms Centre.RightM.three
#print axioms Centre.left_step
#print axioms Centre.right_step
#print axioms Centre.mrefl
#print axioms Centre.mmeet
#print axioms Centre.mtie_rtie
#print axioms Centre.rtie_mtie
#print axioms Centre.meet_keeps
#print axioms Centre.rtie_left_fw
#print axioms Centre.rtie_right_fw
#print axioms Centre.rtie_reads_yx
#print axioms Centre.mtie_reads_zy
