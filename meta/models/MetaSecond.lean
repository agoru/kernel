module

public import Meta882
public import MetaThetaP
public import MetaTheta
public import MetaMate
public import MetaLengths

/-! # Metatheorems: `S3` as the second model of the separations read in the permutation models

**A metatheorem**. Statements about the rules read in `S3` (`MetaLengths`), a permutation model of the eleven lines with
no count, with Lean's core library: never a step of a derivation (the header of `MetaLines`).

The lines state a separation as a collapse rule alone, from the separated tie to a tie of two letters. `S3` holds the
eleven lines with every two letters apart (`s3_lines`, `s3_letters`), and it ties every pair that the files `Meta882`,
`MetaTheta`, `MetaMate` and `MetaThetaP` keep apart, so no collapse rule takes any of them to two letters:
- the pairs of length five of `Meta882` and their reversals, with every string of even length in front, `r u ~ r v`,
  or its reversal behind, `ū r̄ ~ v̄ r̄` (`s3_pre`, `s3_post`, `no_collapse_882_pre`, `no_collapse_882_post`);
- each of the 687 pairs that `M48` keeps apart (`Tm.Closed`, `closed_ev`, `s3_rest`, `no_collapse_rest`);
- the closing at `xyz` at `1`, `(xyz)² w ~ L w` at every word `w`, and the pair `(xyz)³`, `L xyz` of `MetaThetaP`
  (`no_collapse_clos1`, `no_collapse_copies`);
- the whole family of (P162) (`s3_p162`, `no_collapse_p162`), which `MetaMate` keeps apart from (G*).

The pair `x`, `x x x` of `MetaLengths` is a member of the cubes, whose family `S3` holds (`s3_idem_no_collapse`).
-/

@[expose] public section

namespace Tristar3.Meta

/-- a word that names no word variable -/
def Tm.Closed : Tm → Prop
  | .F => True
  | .B => True
  | .T => True
  | .v _ => False
  | .tri p q r => p.Closed ∧ q.Closed ∧ r.Closed

/-- that a word names no word variable is decided along its writing -/
def Tm.closedDec : ∀ t : Tm, Decidable t.Closed
  | .F => isTrue trivial
  | .B => isTrue trivial
  | .T => isTrue trivial
  | .v _ => isFalse id
  | .tri p q r =>
    match Tm.closedDec p, Tm.closedDec q, Tm.closedDec r with
    | isTrue hp, isTrue hq, isTrue hr => isTrue ⟨hp, hq, hr⟩
    | isFalse hp, _, _ => isFalse (fun h => hp h.1)
    | _, isFalse hq, _ => isFalse (fun h => hq h.2.1)
    | _, _, isFalse hr => isFalse (fun h => hr h.2.2)

instance : DecidablePred Tm.Closed := Tm.closedDec

/-- a word that names no word variable is read alike at every two readings of the word variables -/
theorem closed_ev {n : Nat} (F B T : Perm n) (ρ ρ' : Nat → Perm n) :
    ∀ t : Tm, t.Closed → t.ev qtri F B T ρ = t.ev qtri F B T ρ'
  | .F, _ => rfl
  | .B, _ => rfl
  | .T, _ => rfl
  | .tri p q r, ⟨hp, hq, hr⟩ => by
    show qtri (p.ev qtri F B T ρ) (q.ev qtri F B T ρ) (r.ev qtri F B T ρ) =
      qtri (p.ev qtri F B T ρ') (q.ev qtri F B T ρ') (r.ev qtri F B T ρ')
    rw [closed_ev F B T ρ ρ' p hp, closed_ev F B T ρ ρ' q hq, closed_ev F B T ρ ρ' r hr]

/-- in `S3`, a tie carried by every string in front -/
theorem s3_pre (ρ : Nat → Perm 3) {s t : Tm} (h : qtie (es3 ρ s) (es3 ρ t)) :
    ∀ r : List (L3 × L3), qtie (es3 ρ (pre r s)) (es3 ρ (pre r t))
  | [] => h
  | _ :: l => qtie_tri (fun _ _ => rfl) (fun _ _ => rfl) (s3_pre ρ h l)

/-- in `S3`, a tie carried by every string behind, reversed -/
theorem s3_post (ρ : Nat → Perm 3) {s t : Tm} (h : qtie (es3 ρ s) (es3 ρ t)) :
    ∀ r : List (L3 × L3), qtie (es3 ρ (post s r)) (es3 ρ (post t r))
  | [] => h
  | _ :: l => qtie_tri (s3_post ρ h l) (fun _ _ => rfl) (fun _ _ => rfl)

/-- in `S3`, a tie of two words that name no word variable, read at one reading, holds at every reading -/
theorem s3_closed {s t : Tm} (hs : s.Closed) (ht : t.Closed) (h : qtie (es3 (fun _ => s3T) s) (es3 (fun _ => s3T) t))
    (ρ : Nat → Perm 3) : qtie (es3 ρ s) (es3 ρ t) := by
  show qtie (s.ev qtri s3F s3B s3T ρ) (t.ev qtri s3F s3B s3T ρ)
  rw [closed_ev s3F s3B s3T ρ (fun _ => s3T) s hs, closed_ev s3F s3B s3T ρ (fun _ => s3T) t ht]
  exact h

/-- `S3` ties the pairs of length five of `Meta882` and their reversals -/
theorem s3_882 : (u5.Closed ∧ v5.Closed ∧ qtie (es3 (fun _ => s3T) u5) (es3 (fun _ => s3T) v5)) ∧
    (u5r.Closed ∧ v5r.Closed ∧ qtie (es3 (fun _ => s3T) u5r) (es3 (fun _ => s3T) v5r)) := by
  decide

/-- no collapse rule takes `r u ~ r v`, nor `r ū ~ r v̄`, to two letters, for every string `r` -/
theorem no_collapse_882_pre (r : List (L3 × L3)) :
    NoCollapse (Pair (pre r u5) (pre r v5)) ∧ NoCollapse (Pair (pre r u5r) (pre r v5r)) :=
  ⟨fun a b hab => not_implies s3_lines
      (fun s t h ρ => by
        rw [h.1, h.2]
        exact s3_pre ρ (s3_closed s3_882.1.1 s3_882.1.2.1 s3_882.1.2.2 ρ) r)
      (fun _ => s3T) (s3_letters a b hab),
    fun a b hab => not_implies s3_lines
      (fun s t h ρ => by
        rw [h.1, h.2]
        exact s3_pre ρ (s3_closed s3_882.2.1 s3_882.2.2.1 s3_882.2.2.2 ρ) r)
      (fun _ => s3T) (s3_letters a b hab)⟩

/-- no collapse rule takes `u r̄ ~ v r̄`, nor `ū r̄ ~ v̄ r̄`, to two letters, for every string `r` -/
theorem no_collapse_882_post (r : List (L3 × L3)) :
    NoCollapse (Pair (post u5 r) (post v5 r)) ∧ NoCollapse (Pair (post u5r r) (post v5r r)) :=
  ⟨fun a b hab => not_implies s3_lines
      (fun s t h ρ => by
        rw [h.1, h.2]
        exact s3_post ρ (s3_closed s3_882.1.1 s3_882.1.2.1 s3_882.1.2.2 ρ) r)
      (fun _ => s3T) (s3_letters a b hab),
    fun a b hab => not_implies s3_lines
      (fun s t h ρ => by
        rw [h.1, h.2]
        exact s3_post ρ (s3_closed s3_882.2.1 s3_882.2.2.1 s3_882.2.2.2 ρ) r)
      (fun _ => s3T) (s3_letters a b hab)⟩

set_option maxRecDepth 20000 in
/-- `S3` ties each of the 687 pairs that `M48` keeps apart, each pair naming no word variable -/
theorem s3_rest :
    AllL (fun q => q.1.Closed ∧ q.2.Closed ∧ qtie (es3 (fun _ => s3T) q.1) (es3 (fun _ => s3T) q.2)) thetaRest := by
  decide +kernel

/-- a pair that `S3` ties, read at one reading, has no collapse form -/
theorem no_collapse_imp : ∀ l : List (Tm × Tm),
    AllL (fun q => q.1.Closed ∧ q.2.Closed ∧ qtie (es3 (fun _ => s3T) q.1) (es3 (fun _ => s3T) q.2)) l →
      AllL (fun q => NoCollapse (Pair q.1 q.2)) l
  | [], _ => trivial
  | _ :: l, ⟨⟨hs, ht, h⟩, hl⟩ =>
    ⟨fun a b hab => not_implies s3_lines
        (fun s t hst ρ => by
          rw [hst.1, hst.2]
          exact s3_closed hs ht h ρ)
        (fun _ => s3T) (s3_letters a b hab),
      no_collapse_imp l hl⟩

/-- no collapse rule takes any of the 687 pairs that `M48` keeps apart to two letters -/
theorem no_collapse_rest : AllL (fun q => NoCollapse (Pair q.1 q.2)) thetaRest := no_collapse_imp thetaRest s3_rest

/-- no collapse rule takes the closing at `xyz` at `1`, `(xyz)² w ~ L w` at every word, to two letters -/
theorem no_collapse_clos1 : NoCollapse (Clos 1) := fun a b hab =>
  not_implies s3_lines
    (fun s t h ρ =>
      match h with
      | ⟨w, hs, ht⟩ => by
        rw [hs, ht]
        exact qtie_pre_of s3F s3B s3T ρ w (xyzp 1) (lp 1) (by decide))
    (fun _ => s3T) (s3_letters a b hab)

/-- no collapse rule takes `(xyz)³ ~ L xyz` to two letters -/
theorem no_collapse_copies : NoCollapse (Pair (wstr (xyzs 3)) (wstr (lxyzs 1))) := fun a b hab =>
  not_implies s3_lines
    (fun s t h ρ => by
      rw [h.1, h.2, wstr_ev s3F s3B s3T ρ (fun _ => s3T), wstr_ev s3F s3B s3T ρ (fun _ => s3T)]
      decide)
    (fun _ => s3T) (s3_letters a b hab)

/-- in `S3` the strings of (P162) have one permutation, at every two letters -/
theorem s3_p162 (x y : L3) :
    ∀ i, i < 3 → (qcv s3F s3B s3T (p162l x y)).f i = (qcv s3F s3B s3T (p162r x y)).f i := by
  cases x <;> cases y <;> decide

/-- no collapse rule takes the whole family of (P162) to two letters -/
theorem no_collapse_p162 : NoCollapse P162 := fun a b hab =>
  not_implies s3_lines
    (fun s t h ρ =>
      match h with
      | ⟨x, y, w, hs, ht⟩ => by
        rw [hs, ht]
        exact qtie_pre_of s3F s3B s3T ρ w (p162l x y) (p162r x y) (s3_p162 x y))
    (fun _ => s3T) (s3_letters a b hab)

#print axioms closed_ev
#print axioms s3_pre
#print axioms s3_post
#print axioms s3_closed
#print axioms s3_882
#print axioms no_collapse_882_pre
#print axioms no_collapse_882_post
#print axioms s3_rest
#print axioms no_collapse_imp
#print axioms no_collapse_rest
#print axioms no_collapse_clos1
#print axioms no_collapse_copies
#print axioms s3_p162
#print axioms no_collapse_p162

end Tristar3.Meta
