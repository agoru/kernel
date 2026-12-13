module

prelude

/-!
# Three letters: the word, the positive tie

A prelude over three letters, written for the files of this folder alone. It imports nothing and declares no
inductive type, so no recursor, no `Eq`, `Or`, `And`, `Exists` and no axiom exist here. Every theorem here passes
the core gate of `lean/check.sh`: it rests on none of the marks `REC`, `NAT`, `STEP`, `MAPS`, `PAIR`, `CARRIER`,
`ONESTEP` and `EMPTY`, as `lean/axioms/AuditDeep.lean` defines them.

| definition | holds | parts |
|---|---|---|
| word | a carrier `X` | `Word.A`, `Word.B`, `Word.C`, `Word.tri` |
| written | a predicate `Q` | the three letters, the triplet |
| tie | a relation `R` | reflexivity, the meet, the congruence, the nesting tie |

- The word is the Church word over three letters `A`, `B`, `C` and the triplet `tri u c w`, written `[u c w]` in the
  comments. A word is applied to a carrier only inside `Word.tri`; no definition reads a word by its value.
- `Written x y z w`: `w` is written from the three words `x`, `y`, `z` by the triplet. The statements of this folder
  are at any three words, so at the three letters in each of their six orders at once.
- `ETie`: the positive tie (reflexivity, the meet of two words tied to one, the congruence in the three places, and the
  nesting tie: the three nestings of five words `[[a b c] d e] ~ [a [b c d] e] ~ [a b [c d e]]`, the middle one
  between the two others). Every place of the act is read alike. The lift `[[a b c] d e] ~ [a b [c d e]]` is a
  theorem (`elift`). It has no undo, no odnu and no agreement.
- `Dual x y z u v`: `v` is the dual of `u` in the frame: `x` and `z` exchanged, `y` kept, each triplet read backwards.
  A generated relation: it holds the three letters' exchanges and is closed under the act read backwards.
-/

@[expose] public section

namespace Centre

/-! ## The word -/

def Word : Type 1 := ∀ (X : Type), X → X → X → (X → X → X → X) → X

noncomputable def Word.A : Word := fun _ a _ _ _ => a

noncomputable def Word.B : Word := fun _ _ b _ _ => b

noncomputable def Word.C : Word := fun _ _ _ c _ => c

noncomputable def Word.tri (u c v : Word) : Word :=
  fun X a b c' t => t (u X a b c' t) (c X a b c' t) (v X a b c' t)

/-- the words written from three words by the triplet -/
def Written (x y z w : Word) : Prop :=
  ∀ (Q : Word → Prop), Q x → Q y → Q z → (∀ (u c v : Word), Q u → Q c → Q v → Q (Word.tri u c v)) → Q w

theorem Written.left (x y z : Word) : Written x y z x := fun _ h _ _ _ => h

theorem Written.mid (x y z : Word) : Written x y z y := fun _ _ h _ _ => h

theorem Written.right (x y z : Word) : Written x y z z := fun _ _ _ h _ => h

theorem Written.tri {x y z u c v : Word} (hu : Written x y z u) (hc : Written x y z c) (hv : Written x y z v) :
    Written x y z (Word.tri u c v) :=
  fun Q hx hy hz t => t u c v (hu Q hx hy hz t) (hc Q hx hy hz t) (hv Q hx hy hz t)

/-! ## The positive tie -/

def ETie (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (x : Word), R x x) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    (∀ (a b c d e : Word), R (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e))) →
    R u v

theorem erefl (x : Word) : ETie x x := fun _ r _ _ _ _ => r x

theorem emeet {s a c : Word} (h : ETie s a) (k : ETie s c) : ETie a c :=
  fun R r m cg lf ce => m (h R r m cg lf ce) (k R r m cg lf ce)

theorem eback {a b : Word} (h : ETie a b) : ETie b a := emeet h (erefl a)

theorem etrans {a b c : Word} (h : ETie a b) (k : ETie b c) : ETie a c := emeet (eback h) k

theorem econg {u u' c c' v v' : Word} (hu : ETie u u') (hc : ETie c c') (hv : ETie v v') :
    ETie (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m cg lf ce => cg (hu R r m cg lf ce) (hc R r m cg lf ce) (hv R r m cg lf ce)

theorem eN12 (a b c d e : Word) : ETie (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) :=
  fun _ _ _ _ n1 _ => n1 a b c d e

theorem eN23 (a b c d e : Word) : ETie (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  fun _ _ _ _ _ n2 => n2 a b c d e

/-- the lift is a theorem: the first nesting tied to the last through the middle one -/
theorem elift (a b c d e : Word) : ETie (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  etrans (eN12 a b c d e) (eN23 a b c d e)

/-! ## The duality of a frame -/

/-- `v` is the dual of `u` in the frame `(x, y, z)`: `x` and `z` exchanged, `y` kept, each triplet read backwards -/
def Dual (x y z u v : Word) : Prop :=
  ∀ (Q : Word → Word → Prop), Q x z → Q z x → Q y y →
    (∀ {u u' c c' w w' : Word}, Q u u' → Q c c' → Q w w' → Q (Word.tri u c w) (Word.tri w' c' u')) → Q u v

theorem Dual.xz (x y z : Word) : Dual x y z x z := fun _ h _ _ _ => h

theorem Dual.zx (x y z : Word) : Dual x y z z x := fun _ _ h _ _ => h

theorem Dual.yy (x y z : Word) : Dual x y z y y := fun _ _ _ h _ => h

theorem Dual.tri {x y z u u' c c' w w' : Word} (hu : Dual x y z u u') (hc : Dual x y z c c') (hw : Dual x y z w w') :
    Dual x y z (Word.tri u c w) (Word.tri w' c' u') :=
  fun Q a b d t => t (hu Q a b d t) (hc Q a b d t) (hw Q a b d t)

/-- the duality is an involution, as a relation -/
theorem Dual.symm {x y z u v : Word} (h : Dual x y z u v) : Dual x y z v u :=
  h (fun a b => Dual x y z b a) (Dual.zx x y z) (Dual.xz x y z) (Dual.yy x y z) (fun hu hc hw => Dual.tri hw hc hu)

end Centre

#print axioms Centre.Written.left
#print axioms Centre.Written.mid
#print axioms Centre.Written.right
#print axioms Centre.Written.tri
#print axioms Centre.erefl
#print axioms Centre.emeet
#print axioms Centre.eback
#print axioms Centre.etrans
#print axioms Centre.econg
#print axioms Centre.eN12
#print axioms Centre.eN23
#print axioms Centre.elift
#print axioms Centre.Dual.xz
#print axioms Centre.Dual.zx
#print axioms Centre.Dual.yy
#print axioms Centre.Dual.tri
#print axioms Centre.Dual.symm