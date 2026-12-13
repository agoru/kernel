module

prelude
public import NF3

/-!
# The pairs of the presentation, and the tie of each

In the plain writing. Every theorem here passes the core gate of `lean/check.sh`: it rests on none of the marks `REC`,
`NAT`, `STEP`, `MAPS`, `PAIR`, `CARRIER`, `ONESTEP` and `EMPTY`, as `lean/axioms/AuditDeep.lean` defines them.

The free model of the centre tie is the part of odd length of the monoid `<x, y, z | yx = xz = zy>`, every place of the
act read alike. A move at two consecutive positions exchanges two of the pairs `yx`, `xz`, `zy`, at any position. On a
right comb `[s1 s2 [s3 s4 [... sn]]]` a pair is the first two places of an act (a front pair), or the last two places
of the last act, or it lies across two acts (a back pair); read plainly, the front pairs and the back pairs are the
same three.

**What is compiled here** (under `prelude`, `#print axioms` empty): `FPair`, `BPair`, the front and the back pairs as
generated predicates, with `fpair_*` and `bpair_*`; `fpair_tie`, `bpair_tie`: each front pair is tied to `[x z W]`
before every word `W`, each back pair to `[l x z]` after every word `l`.

The moves themselves are not here: `Move`, the least relation that holds the exchanges and carries them into the third
place of an act, is a least relation classed `ONESTEP`. `Move`, `Joined`, `move_tie`, `joined_tie` and
`tied_of_joined` are in `lean/steps/Move3Steps.lean`, which the bridge imports and no kernel file does.
-/

@[expose] public section

namespace Tristar3

section
variable {x y z : Word}

/-- the front pairs, the three writings of the centre at the first two places of an act: `yx`, `xz`, `zy` -/
def FPair (x y z a b : Word) : Prop := ∀ (R : Word → Word → Prop), R y x → R x z → R z y → R a b

/-- the back pairs, the three writings of the centre across two acts or at the last two places: the same three -/
def BPair (x y z a b : Word) : Prop := ∀ (R : Word → Word → Prop), R y x → R x z → R z y → R a b

theorem fpair_yx : FPair x y z y x := fun _ h _ _ => h
theorem fpair_xz : FPair x y z x z := fun _ _ h _ => h
theorem fpair_zy : FPair x y z z y := fun _ _ _ h => h
theorem bpair_yx : BPair x y z y x := fun _ h _ _ => h
theorem bpair_xz : BPair x y z x z := fun _ _ h _ => h
theorem bpair_zy : BPair x y z z y := fun _ _ _ h => h

/-- each front pair is tied to `[x z W]`, before every word -/
theorem fpair_tie {a b : Word} (W : Word) (h : FPair x y z a b) :
    TTie x y z (Word.tri a b W) (Word.tri x z W) :=
  h (fun a b => TTie x y z (Word.tri a b W) (Word.tri x z W)) (tF_yx_xz W) (trefl _) (tF_zy_xz W)

/-- each back pair is tied to `[l x z]`, after every word -/
theorem bpair_tie {a b : Word} (l : Word) (h : BPair x y z a b) :
    TTie x y z (Word.tri l a b) (Word.tri l x z) :=
  h (fun a b => TTie x y z (Word.tri l a b) (Word.tri l x z)) (tB_yx_xz l) (trefl _) (tB_zy_xz l)
end

#print axioms fpair_yx
#print axioms fpair_xz
#print axioms fpair_zy
#print axioms bpair_yx
#print axioms bpair_xz
#print axioms bpair_zy
#print axioms fpair_tie
#print axioms bpair_tie
end Tristar3
