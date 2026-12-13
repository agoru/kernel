module

prelude
public import Move3
public import NF3Steps

/-!
# The moves of the presentation are ties: the one-step part of Move3 that the bridge reads

Not kernel. `lean/steps/` holds exactly the one-step theorems that `lean/bridge/` imports or that the article cites,
with the one-step theorems and definitions they use; here those of the part of `Move3` that the kernel leaves out.
Each rests on a least predicate classed `ONESTEP` by `lean/axioms/AuditDeep.lean`: `Move`, which carries an
exchange into the third place of an act, one act at a time.

- `Move`: the least relation that holds the exchanges of the front pairs and of the back pairs (`FPair`, `BPair` of
  `Move3`) and carries them into the third place of an act; `Joined`: the least relation that holds the moves and is
  reflexive and closed under the meet of two words joined to one.
- `move_tie`: every move is a tie. `joined_tie`, `joined_meet`, `joined_move`: words joined by moves are tied.
  `tied_of_joined`: two words tied to joined words are tied.

What is not here is the reading of the presentation itself, that equal evaluations of two right combs are joined by
moves; it is the definition of a presented monoid, read through the places, and the bridge reads it.

Under `prelude`, no inductive type, no recursor, no axiom. Imported by `lean/bridge/` alone, outside
`lean/steps/`, and never by `lean/ternary/` or `lean/letters/`, whose files import only files of their own folder
(`lean/check.sh` checks both).
-/

@[expose] public section

namespace Tristar3

section

variable {x y z : Word}

/-- one move of the presentation, read on a right comb -/
def Move (x y z u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop),
    (∀ {a b a' b' : Word} (W : Word), FPair x y z a b → FPair x y z a' b' →
      R (Word.tri a b W) (Word.tri a' b' W)) →
    (∀ {a b a' b' : Word} (l : Word), BPair x y z a b → BPair x y z a' b' →
      R (Word.tri l a b) (Word.tri l a' b')) →
    (∀ {a b a' b' : Word} (l q r : Word), BPair x y z a b → BPair x y z a' b' →
      R (Word.tri l a (Word.tri b q r)) (Word.tri l a' (Word.tri b' q r))) →
    (∀ {u v : Word} (a b : Word), R u v → R (Word.tri a b u) (Word.tri a b v)) →
    R u v

/-- words joined by moves: the least relation holding the moves, reflexive, and closed under the meet -/
def Joined (x y z u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {a b : Word}, Move x y z a b → R a b) →
    R u v

/-- every move is a tie -/
theorem move_tie {u v : Word} (h : Move x y z u v) : TTie x y z u v :=
  h (TTie x y z)
    (fun W ha hb => ttrans (fpair_tie W ha) (tback (fpair_tie W hb)))
    (fun l ha hb => ttrans (bpair_tie l ha) (tback (bpair_tie l hb)))
    (fun l _ _ ha hb => tbpair (ttrans (bpair_tie l ha) (tback (bpair_tie l hb))))
    (fun _ _ k => tpush k)

/-- words joined by moves are tied -/
theorem joined_tie {u v : Word} (h : Joined x y z u v) : TTie x y z u v :=
  h (TTie x y z) trefl tmeet move_tie

/-- the meet of two joins is a join -/
theorem joined_meet {s a c : Word} (h : Joined x y z s a) (k : Joined x y z s c) : Joined x y z a c :=
  fun R r m g => m (h R r m g) (k R r m g)

/-- one move is a join -/
theorem joined_move {u v : Word} (h : Move x y z u v) : Joined x y z u v := fun _ _ _ g => g h

/-- two words tied to joined words are tied -/
theorem tied_of_joined {u v C D : Word} (hu : TTie x y z u C) (hv : TTie x y z v D) (h : Joined x y z C D) :
    TTie x y z u v :=
  ttrans hu (ttrans (joined_tie h) (tback hv))

end

#print axioms move_tie

#print axioms joined_tie

#print axioms joined_meet

#print axioms joined_move

#print axioms tied_of_joined

end Tristar3
