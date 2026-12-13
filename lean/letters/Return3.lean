module

prelude
public import Letters3

/-!
# The tie with the cancellation of a first place

`CTie` is the positive tie (the congruence and the nesting tie, every place read alike) with the cancellation of a
first place, `[u c w] ~ [u' c w]` gives `u ~ u'`, and nothing else: no undo, no odnu, no agreement, no meet. Every theorem here passes the core gate of `lean/check.sh`: it
rests on none of the marks `REC`, `NAT`, `STEP`, `MAPS`, `PAIR`, `CARRIER`, `ONESTEP` and `EMPTY`, as
`lean/axioms/AuditDeep.lean` defines them.

**What is compiled here** (under `prelude`, `#print axioms` empty): the rules of `CTie` as theorems (`crefl`, `cmeet`,
`cback`, `ctrans`, `ccong`), `ccancel`, and `ctie_of_e`: the positive tie is inside `CTie`.

What the cancellation does with a return reads the counts of a frame, a least predicate classed `ONESTEP`, and it is
not stated here. That no return exists is a fact of a model, never a theorem of this
tie: the six-point model of the centre tie, the letters as the three transpositions of three things, keeps the
cancellation and has a return.

Under `prelude`: no inductive type, no recursor, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Centre

open Word

/-- the positive tie with the cancellation of a first place -/
def CTie (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (a : Word), R a a) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v')) →
    (∀ (a b c d e : Word), R (tri (tri a b c) d e) (tri a (tri b c d) e)) →
    (∀ (a b c d e : Word), R (tri a (tri b c d) e) (tri a b (tri c d e))) →
    (∀ {u u' c w : Word}, R (tri u c w) (tri u' c w) → R u u') → R u v

theorem crefl (a : Word) : CTie a a := fun _ r _ _ _ _ _ => r a

theorem cmeet {s a c : Word} (h : CTie s a) (k : CTie s c) : CTie a c :=
  fun R r m cg n1 n2 cn => m (h R r m cg n1 n2 cn) (k R r m cg n1 n2 cn)

theorem cback {a b : Word} (h : CTie a b) : CTie b a := cmeet h (crefl a)

theorem ctrans {a b c : Word} (h : CTie a b) (k : CTie b c) : CTie a c := cmeet (cback h) k

theorem ccong {u u' c c' v v' : Word} (hu : CTie u u') (hc : CTie c c') (hv : CTie v v') :
    CTie (tri u c v) (tri u' c' v') :=
  fun R r m cg n1 n2 cn => cg (hu R r m cg n1 n2 cn) (hc R r m cg n1 n2 cn) (hv R r m cg n1 n2 cn)

/-- the one rule beyond the positive tie -/
theorem ccancel {u u' c w : Word} (h : CTie (tri u c w) (tri u' c w)) : CTie u u' :=
  fun R r m cg n1 n2 cn => cn (h R r m cg n1 n2 cn)

theorem ctie_of_e {u v : Word} (h : ETie u v) : CTie u v := fun R r m cg n1 n2 _ => h R r m cg n1 n2

end Centre

#print axioms Centre.crefl
#print axioms Centre.cmeet
#print axioms Centre.cback
#print axioms Centre.ctrans
#print axioms Centre.ccong
#print axioms Centre.ccancel
#print axioms Centre.ctie_of_e