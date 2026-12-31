module

public import Least11
public import Quandle

/-!
# Bridge: what the prelude derives from finitely many premises

**A bridge**: this file is not a kernel file. `Least11P P F B T u v` holds when every relation on words that holds the
eleven lines (the prelude's laws in an eleven-law form, `Least11`) at the letters `F`, `B`, `T` and ties the two words
of each pair of the list `P` ties `u` and `v`: the words it ties are those that the eleven rules derive from the
premises `P`.

* `qd3`: the quandle of the three letters, each letter the exchange of the two others.
* `prem_iff`: the least relation is the tie `KD` of `Quandle` at the three letters and the exponent three: the prelude
  derives the clauses and the ties of the sixth powers in front of every word (`q6_free11`), and they give its lines.
* `group_reading`: **the eleven rules with the premises `P` derive a tie of two words exactly when the two strings are
  equal in the group of `Q6` with the premises as further relations** (`GpEq P`): the group with the generators `x`,
  `y`, `z`, the six clauses, the equal sixth powers and the premises. Any words `u_i`, `v_i` may be premises.
* `rel_reading`: so a relation that holds the eleven lines ties two words exactly when they are equal in the group of
  `Q6` with finitely many pairs that it ties as further relations.
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
open Tristar3 Qn

/-- the quandle of the three letters -/
def qd3 : Qd G where
  tw := G.tws
  self := G.tws_self
  invol := G.tws_tws
  dist := by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  same := G.same
  same_eq := G.eq_of_same
  same_self := G.same_self

/-- the least relation on words that holds the eleven lines (the prelude's laws in an eleven-law form) at the letters
`F`, `B`, `T` and ties the two words of each pair of a list `P` -/
def Least11P (P : List (Word × Word)) (F B T : Word) (u v : Word) : Prop :=
  ∀ (K : Word → Word → Prop),
    (∀ u v a c : Word, K u v → K (Word.tri a u c) (Word.tri a v c)) →
    (∀ a b u v : Word, K (Word.tri a b u) (Word.tri a b v) → K u v) →
    (∀ a b u v : Word, K (Word.tri u a b) (Word.tri v a b) → K u v) →
    (K (Word.tri B T (Word.tri T T T)) (Word.tri T T (Word.tri T F T))) →
    (K (Word.tri F T (Word.tri T T T)) (Word.tri T T (Word.tri T B T))) →
    (K (Word.tri T F (Word.tri F F F)) (Word.tri F F (Word.tri F B F))) →
    (K (Word.tri B F (Word.tri F F F)) (Word.tri F F (Word.tri F T F))) →
    (K (Word.tri T B (Word.tri B B B)) (Word.tri B B (Word.tri B F B))) →
    (K (Word.tri F B (Word.tri B B B)) (Word.tri B B (Word.tri B T B))) →
    (∀ a b c : Word, K a c → K b c → K a b) →
    (∀ a b l d e : Word, K (Word.tri (Word.tri a b l) d e) (Word.tri a (Word.tri b l d) e)) →
    (∀ p : Word × Word, p ∈ P → K p.1 p.2) →
    K u v

/-- a word as a term over the three letters -/
noncomputable def toW (u : Word) : Wd G :=
  Word.rec (motive := fun _ => Wd G) (.lf .x) (.lf .z) (.lf .y) (fun _ _ _ u c v => .tri u c v) u

/-- a term over the three letters as a word -/
def frW : Wd G → Word
  | .lf .x => .A
  | .lf .z => .B
  | .lf .y => .C
  | .tri u c v => .tri (frW u) (frW c) (frW v)

theorem fr_to (u : Word) : frW (toW u) = u :=
  Word.rec (motive := fun u => frW (toW u) = u) rfl rfl rfl (fun u c v hu hc hv => by
    show Word.tri (frW (toW u)) (frW (toW c)) (frW (toW v)) = _
    rw [hu, hc, hv]) u

theorem st_to (u : Word) : st (toW u) = str u :=
  Word.rec (motive := fun u => st (toW u) = str u) rfl rfl rfl (fun u c v hu hc hv => by
    show st (toW u) ++ (st (toW c) ++ st (toW v)) = (str u ++ str c) ++ str v
    rw [hu, hc, hv, app_assoc]) u

theorem str_fr : ∀ u : Wd G, str (frW u) = st u
  | .lf .x => rfl
  | .lf .z => rfl
  | .lf .y => rfl
  | .tri u c v => by
    show (str (frW u) ++ str (frW c)) ++ str (frW v) = st u ++ (st c ++ st v)
    rw [str_fr u, str_fr c, str_fr v, app_assoc]

/-- the premises as pairs of terms -/
noncomputable def toP : List (Word × Word) → List (Wd G × Wd G)
  | [] => []
  | p :: P => (toW p.1, toW p.2) :: toP P

theorem mem_toP : ∀ {P : List (Word × Word)} {p : Word × Word}, p ∈ P → (toW p.1, toW p.2) ∈ toP P
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ h => .tail _ (mem_toP h)

theorem of_mem_toP : ∀ {P : List (Word × Word)} {p : Wd G × Wd G}, p ∈ toP P → ∃ r, r ∈ P ∧ p = (toW r.1, toW r.2)
  | r :: _, _, .head _ => ⟨r, .head _, rfl⟩
  | _ :: _, _, .tail _ h => by
    obtain ⟨r, m, e⟩ := of_mem_toP h
    exact ⟨r, .tail _ m, e⟩

section
variable {P : List (Word × Word)}

/-- what the lines derive without premises they derive with them -/
theorem least_mono {u v : Word} (h : Least11 .C .B .A u v) : Least11P P .C .B .A u v :=
  fun K c f b e1 e2 e3 e4 e5 e6 m n _ => h K c f b e1 e2 e3 e4 e5 e6 m n

/-- strings equal in `Q6` give words that the premises too tie -/
theorem least_q6 {u v : Wd G} (h : QEq (st u) (st v)) : Least11P P .C .B .A (frW u) (frW v) :=
  least_mono (q6_free11.2 (by rw [str_fr, str_fr]; exact h))

theorem prem_iff {u v : Word} : Least11P P .C .B .A u v ↔ KD qd3 1 (toP P) (toW u) (toW v) := by
  constructor
  · intro h
    have cl : ∀ a b : G, KD qd3 1 (toP P) (.tri (.lf b) (.lf a) (.tri (.lf a) (.lf a) (.lf a)))
        (.tri (.lf a) (.lf a) (.tri (.lf a) (.lf (G.tws a b)) (.lf a))) := fun a b => .tab a b (.lf a)
    exact h (fun u v => KD qd3 1 (toP P) (toW u) (toW v)) (fun _ _ a c h => .carry _ _ h) (fun _ _ _ _ h => .pullF h)
      (fun _ _ _ _ h => .pullB h) (cl .x .z) (cl .x .y) (cl .y .x) (cl .y .z) (cl .z .x) (cl .z .y)
      (fun _ _ _ h k => .meet h k) (fun a b l d e => .nest _ _ _ _ _) (fun _ h => .prem (mem_toP h))
  · intro h
    have g : ∀ {u v : Wd G}, KD qd3 1 (toP P) u v → Least11P P .C .B .A (frW u) (frW v) := by
      intro u v h
      induction h with
      | carry a c _ ih =>
        exact fun K c' f b e1 e2 e3 e4 e5 e6 m n p => c' _ _ _ _ (ih K c' f b e1 e2 e3 e4 e5 e6 m n p)
      | pullF _ ih => exact fun K c f b e1 e2 e3 e4 e5 e6 m n p => f _ _ _ _ (ih K c f b e1 e2 e3 e4 e5 e6 m n p)
      | pullB _ ih => exact fun K c f b e1 e2 e3 e4 e5 e6 m n p => b _ _ _ _ (ih K c f b e1 e2 e3 e4 e5 e6 m n p)
      | meet _ _ ih ih' =>
        exact fun K c f b e1 e2 e3 e4 e5 e6 m n p =>
          m _ _ _ (ih K c f b e1 e2 e3 e4 e5 e6 m n p) (ih' K c f b e1 e2 e3 e4 e5 e6 m n p)
      | nest a b l d e => exact fun K c f b e1 e2 e3 e4 e5 e6 m n p => n _ _ _ _ _
      | tab a b w =>
        refine least_q6 ?_
        exact qfw [] (st w) a b
      | lap a b w =>
        refine least_q6 ?_
        exact QEq.step (QStep.mk [] (st w) (QRel.sq a b))
      | prem hp =>
        obtain ⟨r, m, e⟩ := of_mem_toP hp
        rw [e]
        show Least11P P .C .B .A (frW (toW r.1)) (frW (toW r.2))
        rw [fr_to, fr_to]
        exact fun K c f b e1 e2 e3 e4 e5 e6 m' n p => p r m
    have k := g h
    rw [fr_to, fr_to] at k
    exact k

/-- a word in the group with the quandle of the three letters and the premises as terms -/
theorem group_ge {u v : Word} : Least11P P .C .B .A u v ↔ GE qd3 1 (toP P) (ps (str u)) (ps (str v)) := by
  rw [← st_to, ← st_to]
  exact Iff.trans prem_iff kd_iff

end

/-- the relations of the group of `Q6` with premises, on strings of letters and inverses of letters: a letter and its
inverse, the cube clauses, the sixth powers, and the strings of the two words of each premise -/
inductive GpRel (P : List (Word × Word)) : List (Sg G) → List (Sg G) → Prop where
  | inv (a : G) (e : Bool) : GpRel P [(a, e), (a, !e)] []
  | cube (a b : G) : GpRel P (ps [b, a, a, a]) (ps [a, a, a, G.tws a b])
  | six (a b : G) : GpRel P (ps [a, a, a, a, a, a]) (ps [b, b, b, b, b, b])
  | prem {p : Word × Word} : p ∈ P → GpRel P (ps (str p.1)) (ps (str p.2))

/-- equality in that group: the least congruence that holds the relations -/
inductive GpEq (P : List (Word × Word)) : List (Sg G) → List (Sg G) → Prop where
  | refl (s : List (Sg G)) : GpEq P s s
  | rel (l r : List (Sg G)) {s t : List (Sg G)} : GpRel P s t → GpEq P (l ++ (s ++ r)) (l ++ (t ++ r))
  | symm {s t : List (Sg G)} : GpEq P s t → GpEq P t s
  | trans {s t r : List (Sg G)} : GpEq P s t → GpEq P t r → GpEq P s r

section
variable {P : List (Word × Word)}

/-- it is the group of the quandle of the three letters at the exponent three -/
theorem gp_ge {s t : List (Sg G)} : GpEq P s t ↔ GE qd3 1 (toP P) s t := by
  constructor
  · intro h
    induction h with
    | refl s => exact .refl s
    | rel l r h =>
      refine .rel l r ?_
      cases h with
      | inv a e => exact .inv a e
      | cube a b => exact .tab a b
      | six a b => exact .lap a b
      | @prem p m =>
        have k := GR.prem (q := qd3) (j := 1) (mem_toP m)
        rw [st_to, st_to] at k
        exact k
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
  · intro h
    induction h with
    | refl s => exact .refl s
    | rel l r h =>
      refine .rel l r ?_
      cases h with
      | inv a e => exact .inv a e
      | tab a b => exact .cube a b
      | lap a b => exact .six a b
      | prem m =>
        obtain ⟨r, m, e⟩ := of_mem_toP m
        have k := GpRel.prem m
        rw [← st_to, ← st_to] at k
        rw [e]
        exact k
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'

/-- **the group reading of premises**: the eleven rules with finitely many premises derive a tie of two words exactly
when their strings are equal in the group of `Q6` with the premises as further relations -/
theorem group_reading {u v : Word} : Least11P P .C .B .A u v ↔ GpEq P (ps (str u)) (ps (str v)) :=
  group_ge.trans gp_ge.symm

end

/-- a relation that holds the eleven lines ties two words exactly when they are equal in the group of `Q6` with finitely
many pairs that it ties as further relations -/
def RelReading : Prop :=
  ∀ (K : Word → Word → Prop),
    (∀ u v a c : Word, K u v → K (Word.tri a u c) (Word.tri a v c)) →
    (∀ a b u v : Word, K (Word.tri a b u) (Word.tri a b v) → K u v) →
    (∀ a b u v : Word, K (Word.tri u a b) (Word.tri v a b) → K u v) →
    (K (Word.tri .B .A (Word.tri .A .A .A)) (Word.tri .A .A (Word.tri .A .C .A))) →
    (K (Word.tri .C .A (Word.tri .A .A .A)) (Word.tri .A .A (Word.tri .A .B .A))) →
    (K (Word.tri .A .C (Word.tri .C .C .C)) (Word.tri .C .C (Word.tri .C .B .C))) →
    (K (Word.tri .B .C (Word.tri .C .C .C)) (Word.tri .C .C (Word.tri .C .A .C))) →
    (K (Word.tri .A .B (Word.tri .B .B .B)) (Word.tri .B .B (Word.tri .B .C .B))) →
    (K (Word.tri .C .B (Word.tri .B .B .B)) (Word.tri .B .B (Word.tri .B .A .B))) →
    (∀ a b c : Word, K a c → K b c → K a b) →
    (∀ a b l d e : Word, K (Word.tri (Word.tri a b l) d e) (Word.tri a (Word.tri b l d) e)) →
    ∀ u v : Word, K u v ↔
      ∃ P : List (Word × Word), (∀ p : Word × Word, p ∈ P → K p.1 p.2) ∧ GpEq P (ps (str u)) (ps (str v))

theorem rel_reading : RelReading := by
  intro K c f b e1 e2 e3 e4 e5 e6 m n u v
  constructor
  · intro h
    refine ⟨[(u, v)], fun p hp => ?_, ?_⟩
    · cases hp with
      | head => exact h
      | tail _ h' => cases h'
    · refine group_reading.1 (fun K c f b e1 e2 e3 e4 e5 e6 m n p => p (u, v) (.head _))
  · intro ⟨P, hp, h⟩
    exact group_reading.2 h K c f b e1 e2 e3 e4 e5 e6 m n hp

#print axioms fr_to
#print axioms st_to
#print axioms str_fr
#print axioms mem_toP
#print axioms of_mem_toP
#print axioms least_mono
#print axioms least_q6
#print axioms prem_iff
#print axioms group_ge
#print axioms gp_ge
#print axioms group_reading
#print axioms rel_reading

end Tristar3.Bridge
