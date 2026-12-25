module

public import MetaNoFree

/-! # Metatheorems: the crossing map from `M_k(X)` to the twin monoid, and `Q₆` against `Tw`

**A metatheorem**. Statements about monoids on strings, proved by ordinary mathematics, never a step of a derivation
(the header of `MetaLines`).

Let `X` be a set with, at each letter `a`, an involution `τ_a` that fixes `a`, with `τ_{τ_a(b)} = τ_a τ_b τ_a`: an
involutory quandle. Let `k = 2j + 1` be odd, `M_k(X) = ⟨X | b aᵏ = aᵏ τ_a(b), a²ᵏ = b²ᵏ⟩⁺` and the twin monoid
`Tw_k(X) = ⟨X | a bᵏ = τ_a(b)ᵏ a, a²ᵏ = b²ᵏ⟩⁺`, each equality the congruence on strings that its relations generate
(`MRel`, `TRel`, `Cong`). A string reads the permutation `π(a₁ ⋯ aₙ) = τ_{a₁} ⋯ τ_{aₙ}` of the letters (`pi`), and the
crossing map twists each letter by those before it, `χ(a₁ ⋯ aₙ) = b₁ ⋯ bₙ`, `bᵢ = π(a₁ ⋯ aᵢ₋₁)(aᵢ)` (`chi`).

1. `χ(uv) = χ(u) · π(u)(χ(v))` (`chi_append`); `χ` keeps the length, commutes with each `τ_e` and is an involution
   (`length_chi`, `chi_map`, `chi_chi`); it carries equality in `M_k(X)` onto equality in `Tw_k(X)` and back
   (`chi_m_t`, `chi_t_m`, `chi_carries`, `chi_carries_back`): `χ(b aᵏ) = b dᵏ`, `d = τ_b(a)`, and `χ(aᵏ τ_a(b)) = aᵏ b`,
   so each relation goes to a relation, `π` is constant on the classes of each (`m_pi`, `t_pi`), and each `π(v)` keeps
   both (`m_map_pi`, `t_map_pi`).
2. If `M_k(X)` cancels a letter in front, so does `Tw_k(X)`, and behind likewise (`t_cancel_front`, `t_cancel_behind`).
3. `Q₆` is `M_3` of the three letters, and `Tw` its twin monoid (`QRel`, `WRel`, `chi_q_w`). `χ` is not a map of
   monoids (`chi_not_hom`). `Tw` keeps the number of each letter modulo three (`w_cnt`) and `Q₆` does not (`q_moves`),
   so the three counts are three maps of `Tw` to `ℤ/3` that no map from `Q₆` pulls back: no map of strings keeps
   equality from `Q₆` to `Tw`, carries products to products, in their order or reversed, and reaches every class of
   `Tw` (`no_onto`, `no_hom`, `no_anti`), so `Q₆` and `Tw` are neither isomorphic nor anti-isomorphic.
-/

@[expose] public section

namespace Tristar3.Meta

section Quandle

variable {X : Type}

theorem lmap_id : ∀ l : List X, l.map (fun c => c) = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (lmap_id l)

theorem lmap_map (f g : X → X) : ∀ l : List X, (l.map g).map f = l.map (fun c => f (g c))
  | [] => rfl
  | a :: l => congrArg (f (g a) :: ·) (lmap_map f g l)

theorem lmap_append (f : X → X) : ∀ s t : List X, (s ++ t).map f = s.map f ++ t.map f
  | [], _ => rfl
  | a :: s, t => congrArg (f a :: ·) (lmap_append f s t)

theorem lmap_congr {f g : X → X} (h : ∀ c, f c = g c) : ∀ l : List X, l.map f = l.map g
  | [] => rfl
  | a :: l => by
    show f a :: l.map f = g a :: l.map g
    rw [h a, lmap_congr h l]

theorem lmap_replicate (f : X → X) (a : X) : ∀ n : Nat, (List.replicate n a).map f = List.replicate n (f a)
  | 0 => rfl
  | n + 1 => congrArg (f a :: ·) (lmap_replicate f a n)

theorem llength_map (f : X → X) : ∀ l : List X, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (llength_map f l)

/-- the permutation of the letters that a string reads, `π(a₁ ⋯ aₙ) = τ_{a₁} ∘ ⋯ ∘ τ_{aₙ}` -/
def pi (τ : X → X → X) : List X → X → X
  | [], c => c
  | a :: w, c => τ a (pi τ w c)

/-- the crossing map: each letter twisted by the letters before it -/
def chi (τ : X → X → X) : List X → List X
  | [] => []
  | a :: w => a :: (chi τ w).map (τ a)

theorem pi_append (τ : X → X → X) : ∀ s t : List X, ∀ c, pi τ (s ++ t) c = pi τ s (pi τ t c)
  | [], _, _ => rfl
  | a :: s, t, c => congrArg (τ a) (pi_append τ s t c)

/-- `χ(uv) = χ(u) · π(u)(χ(v))` -/
theorem chi_append (τ : X → X → X) : ∀ u v : List X, chi τ (u ++ v) = chi τ u ++ (chi τ v).map (pi τ u)
  | [], v => (lmap_id (chi τ v)).symm
  | a :: u, v => by
    show a :: (chi τ (u ++ v)).map (τ a) = a :: ((chi τ u).map (τ a) ++ (chi τ v).map (pi τ (a :: u)))
    rw [chi_append τ u v, lmap_append, lmap_map]
    rfl

/-- the crossing map keeps the length -/
theorem length_chi (τ : X → X → X) : ∀ w : List X, (chi τ w).length = w.length
  | [] => rfl
  | a :: w => congrArg (· + 1) ((llength_map (τ a) (chi τ w)).trans (length_chi τ w))

/-- the law of the quandle as it is used: `τ_{τ_b(a)} τ_b = τ_b τ_a` -/
theorem conj_of (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (a b c : X) : τ (τ b a) (τ b c) = τ b (τ a c) := by
  rw [hconj, hinv]

/-- the crossing map commutes with each `τ_e` -/
theorem chi_map (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (e : X) :
    ∀ w : List X, chi τ (w.map (τ e)) = (chi τ w).map (τ e)
  | [] => rfl
  | a :: w => by
    show τ e a :: (chi τ (w.map (τ e))).map (τ (τ e a)) = τ e a :: ((chi τ w).map (τ a)).map (τ e)
    rw [chi_map τ hinv hconj e w, lmap_map, lmap_map, lmap_congr (fun c => conj_of τ hinv hconj a e c)]

/-- the crossing map is an involution -/
theorem chi_chi (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) : ∀ w : List X, chi τ (chi τ w) = w
  | [] => rfl
  | a :: w => by
    show a :: (chi τ ((chi τ w).map (τ a))).map (τ a) = a :: w
    rw [chi_map τ hinv hconj a (chi τ w), chi_chi τ hinv hconj w, lmap_map, lmap_congr (fun c => hinv a c), lmap_id]

/-- a power of one letter crosses to itself -/
theorem chi_replicate (τ : X → X → X) (hfix : ∀ a, τ a a = a) (a : X) :
    ∀ n : Nat, chi τ (List.replicate n a) = List.replicate n a
  | 0 => rfl
  | n + 1 => by
    show a :: (chi τ (List.replicate n a)).map (τ a) = a :: List.replicate n a
    rw [chi_replicate τ hfix a n, lmap_replicate, hfix]

/-- an even power of a letter reads the identity -/
theorem pi_even (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (a : X) :
    ∀ n : Nat, ∀ c, pi τ (List.replicate (2 * n) a) c = c
  | 0, _ => rfl
  | n + 1, c => by
    show τ a (τ a (pi τ (List.replicate (2 * n) a) c)) = c
    rw [hinv, pi_even τ hinv a n c]

/-- an odd power of a letter reads its involution -/
theorem pi_odd (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (a : X) (n : Nat) (c : X) :
    pi τ (List.replicate (2 * n + 1) a) c = τ a c :=
  congrArg (τ a) (pi_even τ hinv a n c)

set_option genInjectivity false in
/-- the relations of `M_k(X)`, `k = 2j + 1`: `b aᵏ = aᵏ τ_a(b)` and `a²ᵏ = b²ᵏ` -/
inductive MRel (τ : X → X → X) (j : Nat) : List X → List X → Prop where
  | cube (a b : X) : MRel τ j (b :: List.replicate (2 * j + 1) a) (List.replicate (2 * j + 1) a ++ [τ a b])
  | sixth (a b : X) : MRel τ j (List.replicate (2 * (2 * j + 1)) a) (List.replicate (2 * (2 * j + 1)) b)

set_option genInjectivity false in
/-- the relations of the twin monoid `Tw_k(X)`, `k = 2j + 1`: `a bᵏ = τ_a(b)ᵏ a` and `a²ᵏ = b²ᵏ` -/
inductive TRel (τ : X → X → X) (j : Nat) : List X → List X → Prop where
  | twin (a b : X) : TRel τ j (a :: List.replicate (2 * j + 1) b) (List.replicate (2 * j + 1) (τ a b) ++ [a])
  | sixth (a b : X) : TRel τ j (List.replicate (2 * (2 * j + 1)) a) (List.replicate (2 * (2 * j + 1)) b)

set_option genInjectivity false in
/-- equality in the monoid of the relations `R`: the congruence on strings that they generate -/
inductive Cong (R : List X → List X → Prop) : List X → List X → Prop where
  | refl (w : List X) : Cong R w w
  | eucl (s p c : List X) : Cong R s p → Cong R s c → Cong R p c
  | compat (s s' t t' : List X) : Cong R s s' → Cong R t t' → Cong R (s ++ t) (s' ++ t')
  | rel (s t : List X) : R s t → Cong R s t

/-- each `τ_e` keeps equality in `M_k(X)` -/
theorem m_map (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) (e : X) {u w : List X}
    (g : Cong (MRel τ j) u w) : Cong (MRel τ j) (u.map (τ e)) (w.map (τ e)) := by
  induction g with
  | refl _ => exact .refl _
  | eucl _ _ _ _ _ ih1 ih2 => exact .eucl _ _ _ ih1 ih2
  | compat s s' t t' _ _ ih1 ih2 => rw [lmap_append, lmap_append]; exact .compat _ _ _ _ ih1 ih2
  | rel _ _ r =>
    cases r with
    | cube a b =>
      have r' := MRel.cube (τ := τ) (j := j) (τ e a) (τ e b)
      rw [conj_of τ hinv hconj a e b] at r'
      show Cong (MRel τ j) (τ e b :: (List.replicate (2 * j + 1) a).map (τ e))
        ((List.replicate (2 * j + 1) a ++ [τ a b]).map (τ e))
      rw [lmap_append, lmap_replicate]
      exact .rel _ _ r'
    | sixth a b => rw [lmap_replicate, lmap_replicate]; exact .rel _ _ (MRel.sixth _ _)

/-- each `τ_e` keeps equality in `Tw_k(X)` -/
theorem t_map (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) (e : X) {u w : List X}
    (g : Cong (TRel τ j) u w) : Cong (TRel τ j) (u.map (τ e)) (w.map (τ e)) := by
  induction g with
  | refl _ => exact .refl _
  | eucl _ _ _ _ _ ih1 ih2 => exact .eucl _ _ _ ih1 ih2
  | compat s s' t t' _ _ ih1 ih2 => rw [lmap_append, lmap_append]; exact .compat _ _ _ _ ih1 ih2
  | rel _ _ r =>
    cases r with
    | twin a b =>
      have r' := TRel.twin (τ := τ) (j := j) (τ e a) (τ e b)
      rw [conj_of τ hinv hconj a e b] at r'
      show Cong (TRel τ j) (τ e a :: (List.replicate (2 * j + 1) b).map (τ e))
        ((List.replicate (2 * j + 1) (τ a b) ++ [a]).map (τ e))
      rw [lmap_append, lmap_replicate, lmap_replicate]
      exact .rel _ _ r'
    | sixth a b => rw [lmap_replicate, lmap_replicate]; exact .rel _ _ (TRel.sixth _ _)

/-- the empty string reads the identity -/
theorem map_pi_nil (τ : X → X → X) : ∀ l : List X, l.map (pi τ []) = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (map_pi_nil τ l)

/-- a string with a letter in front reads that letter's involution after the rest -/
theorem map_pi_cons (τ : X → X → X) (a : X) (v : List X) :
    ∀ l : List X, l.map (pi τ (a :: v)) = (l.map (pi τ v)).map (τ a)
  | [] => rfl
  | b :: l => congrArg (τ a (pi τ v b) :: ·) (map_pi_cons τ a v l)

/-- the permutation that a string reads keeps equality in `M_k(X)` -/
theorem m_map_pi (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) {u w : List X} (g : Cong (MRel τ j) u w) :
    ∀ v : List X, Cong (MRel τ j) (u.map (pi τ v)) (w.map (pi τ v))
  | [] => by rw [map_pi_nil, map_pi_nil]; exact g
  | a :: v => by rw [map_pi_cons, map_pi_cons]; exact m_map τ hinv hconj j a (m_map_pi τ hinv hconj j g v)

/-- the permutation that a string reads keeps equality in `Tw_k(X)` -/
theorem t_map_pi (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) {u w : List X} (g : Cong (TRel τ j) u w) :
    ∀ v : List X, Cong (TRel τ j) (u.map (pi τ v)) (w.map (pi τ v))
  | [] => by rw [map_pi_nil, map_pi_nil]; exact g
  | a :: v => by rw [map_pi_cons, map_pi_cons]; exact t_map τ hinv hconj j a (t_map_pi τ hinv hconj j g v)

/-- `π` is constant on the classes of `M_k(X)` -/
theorem m_pi (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) {u w : List X} (g : Cong (MRel τ j) u w) :
    ∀ c, pi τ u c = pi τ w c := by
  induction g with
  | refl _ => exact fun _ => rfl
  | eucl _ _ _ _ _ ih1 ih2 => exact fun c => (ih1 c).symm.trans (ih2 c)
  | compat s s' t t' _ _ ih1 ih2 => intro c; rw [pi_append, pi_append, ih2 c, ih1 (pi τ t' c)]
  | rel _ _ r =>
    cases r with
    | cube a b =>
      intro c
      show τ b (pi τ (List.replicate (2 * j + 1) a) c) = pi τ (List.replicate (2 * j + 1) a ++ [τ a b]) c
      rw [pi_append, pi_odd τ hinv, pi_odd τ hinv]
      show τ b (τ a c) = τ a (τ (τ a b) c)
      rw [hconj, hinv]
    | sixth a b => intro c; rw [pi_even τ hinv, pi_even τ hinv]

/-- `π` is constant on the classes of `Tw_k(X)` -/
theorem t_pi (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) {u w : List X} (g : Cong (TRel τ j) u w) :
    ∀ c, pi τ u c = pi τ w c := by
  induction g with
  | refl _ => exact fun _ => rfl
  | eucl _ _ _ _ _ ih1 ih2 => exact fun c => (ih1 c).symm.trans (ih2 c)
  | compat s s' t t' _ _ ih1 ih2 => intro c; rw [pi_append, pi_append, ih2 c, ih1 (pi τ t' c)]
  | rel _ _ r =>
    cases r with
    | twin a b =>
      intro c
      show τ a (pi τ (List.replicate (2 * j + 1) b) c) = pi τ (List.replicate (2 * j + 1) (τ a b) ++ [a]) c
      rw [pi_append, pi_odd τ hinv, pi_odd τ hinv]
      show τ a (τ b c) = τ (τ a b) (τ a c)
      rw [hconj, hinv]
    | sixth a b => intro c; rw [pi_even τ hinv, pi_even τ hinv]

/-- `χ` carries equality in `M_k(X)` to equality in `Tw_k(X)`: `b aᵏ` and `aᵏ τ_a(b)` cross to `b dᵏ` and `aᵏ b`,
`d = τ_b(a)`, a twin relation, and the even powers to themselves -/
theorem chi_m_t (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (hfix : ∀ a, τ a a = a)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) {u w : List X} (g : Cong (MRel τ j) u w) :
    Cong (TRel τ j) (chi τ u) (chi τ w) := by
  induction g with
  | refl _ => exact .refl _
  | eucl _ _ _ _ _ ih1 ih2 => exact .eucl _ _ _ ih1 ih2
  | compat s s' t t' hs _ ih1 ih2 =>
    rw [chi_append, chi_append, lmap_congr (fun c => (m_pi τ hinv hconj j hs c).symm) (chi τ t')]
    exact .compat _ _ _ _ ih1 (t_map_pi τ hinv hconj j ih2 s)
  | rel _ _ r =>
    cases r with
    | cube a b =>
      have r' := TRel.twin (τ := τ) (j := j) b (τ b a)
      rw [hinv] at r'
      show Cong (TRel τ j) (b :: (chi τ (List.replicate (2 * j + 1) a)).map (τ b))
        (chi τ (List.replicate (2 * j + 1) a ++ [τ a b]))
      rw [chi_append, chi_replicate τ hfix, lmap_replicate]
      show Cong (TRel τ j) _ (List.replicate (2 * j + 1) a ++ [pi τ (List.replicate (2 * j + 1) a) (τ a b)])
      rw [pi_odd τ hinv, hinv]
      exact .rel _ _ r'
    | sixth a b => rw [chi_replicate τ hfix, chi_replicate τ hfix]; exact .rel _ _ (TRel.sixth _ _)

/-- `χ` carries equality in `Tw_k(X)` to equality in `M_k(X)`: `a bᵏ` and `cᵏ a`, `c = τ_a(b)`, cross to `a cᵏ` and
`cᵏ τ_c(a)`, a relation of `M_k(X)`, and the even powers to themselves -/
theorem chi_t_m (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (hfix : ∀ a, τ a a = a)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) {u w : List X} (g : Cong (TRel τ j) u w) :
    Cong (MRel τ j) (chi τ u) (chi τ w) := by
  induction g with
  | refl _ => exact .refl _
  | eucl _ _ _ _ _ ih1 ih2 => exact .eucl _ _ _ ih1 ih2
  | compat s s' t t' hs _ ih1 ih2 =>
    rw [chi_append, chi_append, lmap_congr (fun c => (t_pi τ hinv hconj j hs c).symm) (chi τ t')]
    exact .compat _ _ _ _ ih1 (m_map_pi τ hinv hconj j ih2 s)
  | rel _ _ r =>
    cases r with
    | twin a b =>
      show Cong (MRel τ j) (a :: (chi τ (List.replicate (2 * j + 1) b)).map (τ a))
        (chi τ (List.replicate (2 * j + 1) (τ a b) ++ [a]))
      rw [chi_append, chi_replicate τ hfix, chi_replicate τ hfix, lmap_replicate]
      show Cong (MRel τ j) _
        (List.replicate (2 * j + 1) (τ a b) ++ [pi τ (List.replicate (2 * j + 1) (τ a b)) a])
      rw [pi_odd τ hinv]
      exact .rel _ _ (MRel.cube _ _)
    | sixth a b => rw [chi_replicate τ hfix, chi_replicate τ hfix]; exact .rel _ _ (MRel.sixth _ _)

/-- two strings are equal in `M_k(X)` exactly when their crossings are equal in `Tw_k(X)` -/
theorem chi_carries (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (hfix : ∀ a, τ a a = a)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) (u w : List X) :
    Cong (MRel τ j) u w ↔ Cong (TRel τ j) (chi τ u) (chi τ w) :=
  ⟨chi_m_t τ hinv hfix hconj j, fun g => by
    have g' := chi_t_m τ hinv hfix hconj j g
    rwa [chi_chi τ hinv hconj, chi_chi τ hinv hconj] at g'⟩

/-- two strings are equal in `Tw_k(X)` exactly when their crossings are equal in `M_k(X)` -/
theorem chi_carries_back (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (hfix : ∀ a, τ a a = a)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) (u w : List X) :
    Cong (TRel τ j) u w ↔ Cong (MRel τ j) (chi τ u) (chi τ w) :=
  ⟨chi_t_m τ hinv hfix hconj j, fun g => by
    have g' := chi_m_t τ hinv hfix hconj j g
    rwa [chi_chi τ hinv hconj, chi_chi τ hinv hconj] at g'⟩

/-- if `M_k(X)` cancels a letter in front, so does `Tw_k(X)`: cancel the crossings and carry back -/
theorem t_cancel_front (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (hfix : ∀ a, τ a a = a)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat)
    (hm : ∀ (a : X) (u w : List X), Cong (MRel τ j) (a :: u) (a :: w) → Cong (MRel τ j) u w)
    (a : X) (u w : List X) (g : Cong (TRel τ j) (a :: u) (a :: w)) : Cong (TRel τ j) u w := by
  have g1 : Cong (MRel τ j) ((chi τ u).map (τ a)) ((chi τ w).map (τ a)) := hm a _ _ (chi_t_m τ hinv hfix hconj j g)
  have g2 := m_map τ hinv hconj j a g1
  rw [lmap_map, lmap_map, lmap_congr (fun c => hinv a c), lmap_congr (fun c => hinv a c), lmap_id, lmap_id] at g2
  exact (chi_carries_back τ hinv hfix hconj j u w).2 g2

/-- if `M_k(X)` cancels a letter behind, so does `Tw_k(X)` -/
theorem t_cancel_behind (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (hfix : ∀ a, τ a a = a)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat)
    (hm : ∀ (a : X) (u w : List X), Cong (MRel τ j) (u ++ [a]) (w ++ [a]) → Cong (MRel τ j) u w)
    (a : X) (u w : List X) (g : Cong (TRel τ j) (u ++ [a]) (w ++ [a])) : Cong (TRel τ j) u w := by
  have hp : pi τ u a = pi τ w a := by
    have e := t_pi τ hinv hconj j g (τ a a)
    rw [pi_append, pi_append, show pi τ [a] (τ a a) = a from hinv a a] at e
    exact e
  have g1 := chi_t_m τ hinv hfix hconj j g
  rw [chi_append, chi_append] at g1
  have g2 : Cong (MRel τ j) (chi τ u ++ [pi τ u a]) (chi τ w ++ [pi τ u a]) := by
    have e : (chi τ [a]).map (pi τ w) = [pi τ u a] := by rw [hp]; rfl
    rw [e] at g1
    exact g1
  exact (chi_carries_back τ hinv hfix hconj j u w).2 (hm _ _ _ g2)

end Quandle

theorem tau_tau : ∀ a c : L3, L3.tau a (L3.tau a c) = c := by
  intro a c; cases a <;> cases c <;> rfl

theorem tau_fix : ∀ a : L3, L3.tau a a = a := by
  intro a; cases a <;> rfl

/-- the three letters are an involutory quandle: `τ_{τ_a(b)} = τ_a τ_b τ_a` -/
theorem tau_quandle : ∀ a b c : L3, L3.tau (L3.tau a b) c = L3.tau a (L3.tau b (L3.tau a c)) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- the relations of `Q₆ = M_3` of the three letters -/
abbrev QRel : List L3 → List L3 → Prop := MRel L3.tau 1

/-- the relations of the twin monoid `Tw` of the three letters -/
abbrev WRel : List L3 → List L3 → Prop := TRel L3.tau 1

/-- `χ` carries equality in `Q₆` onto equality in `Tw` and back -/
theorem chi_q_w (u w : List L3) : Cong QRel u w ↔ Cong WRel (chi L3.tau u) (chi L3.tau w) :=
  chi_carries L3.tau tau_tau tau_fix tau_quandle 1 u w

/-- one letter counted at another: `c1` when they are the same letter -/
def L3.one : L3 → L3 → Z3
  | .F, .F => .c1
  | .F, .B => .c0
  | .F, .T => .c0
  | .B, .F => .c0
  | .B, .B => .c1
  | .B, .T => .c0
  | .T, .F => .c0
  | .T, .B => .c0
  | .T, .T => .c1

/-- the number of letters `c` in a string, modulo three -/
def cnt (c : L3) : List L3 → Z3
  | [] => .c0
  | a :: w => (L3.one c a).add (cnt c w)

theorem cnt_append (c : L3) : ∀ s t : List L3, cnt c (s ++ t) = (cnt c s).add (cnt c t)
  | [], _ => rfl
  | a :: s, t => by
    show (L3.one c a).add (cnt c (s ++ t)) = ((L3.one c a).add (cnt c s)).add (cnt c t)
    rw [cnt_append c s t, Z3.add_assoc]

/-- `Tw` keeps the number of each letter modulo three -/
theorem w_cnt (c : L3) {u w : List L3} (g : Cong WRel u w) : cnt c u = cnt c w := by
  induction g with
  | refl _ => rfl
  | eucl _ _ _ _ _ ih1 ih2 => exact ih1.symm.trans ih2
  | compat s s' t t' _ _ ih1 ih2 => rw [cnt_append, cnt_append, ih1, ih2]
  | rel _ _ r =>
    cases r with
    | twin a b => cases a <;> cases b <;> cases c <;> rfl
    | sixth a b => cases a <;> cases b <;> cases c <;> rfl

/-- `Q₆` does not keep the number of each letter modulo three: its relation `y xxx = xxx z` moves one `y` -/
theorem q_moves : Cong QRel [.F, .T, .T, .T] [.T, .T, .T, .B] ∧
    (cnt .F [.F, .T, .T, .T] = cnt .F [.T, .T, .T, .B] → False) :=
  ⟨.rel _ _ (MRel.cube L3.T L3.F), by decide⟩

/-- `χ` is not a map of monoids: `χ(xy) = xz` and `χ(x) χ(y) = xy` are apart in `Tw` -/
theorem chi_not_hom : Cong WRel (chi L3.tau ([.T] ++ [.F])) (chi L3.tau [.T] ++ chi L3.tau [.F]) → False :=
  fun g => by have e := w_cnt .B g; exact Z3.noConfusion e

/-- the product of two residues -/
def Z3.mul : Z3 → Z3 → Z3
  | .c0, _ => .c0
  | .c1, b => b
  | .c2, .c0 => .c0
  | .c2, .c1 => .c2
  | .c2, .c2 => .c1

/-- a residue added once for each letter of a string -/
def Z3.rep (k : Z3) : List L3 → Z3
  | [] => .c0
  | _ :: w => k.add (Z3.rep k w)

theorem Z3.rep_mul (k : Z3) : ∀ w : List L3, Z3.rep k w = k.mul (Z3.rep .c1 w)
  | [] => by cases k <;> rfl
  | _ :: w => by
    show k.add (Z3.rep k w) = k.mul (Z3.c1.add (Z3.rep .c1 w))
    rw [Z3.rep_mul k w]
    generalize Z3.rep .c1 w = m
    cases k <;> cases m <;> rfl

/-- no map of strings keeps equality from `Q₆` to `Tw`, adds the counts of its images as products are added, and has
every string equal in `Tw` to an image: each count modulo three pulled back along it is the same at the three letters,
by the cube clauses, so the images could not reach both `y` and `z` -/
theorem no_onto (f : List L3 → List L3)
    (hadd : ∀ c u v, cnt c (f (u ++ v)) = (cnt c (f u)).add (cnt c (f v)))
    (hkeep : ∀ u w, Cong QRel u w → Cong WRel (f u) (f w))
    (honto : ∀ w, ∃ u, Cong WRel (f u) w) : False := by
  have hnil : ∀ c, cnt c (f []) = .c0 := by
    intro c
    have e : cnt c (f []) = (cnt c (f [])).add (cnt c (f [])) := hadd c [] []
    generalize cnt c (f []) = m at e
    cases m <;> first | rfl | exact Z3.noConfusion e
  have hcube : ∀ c a b, cnt c (f [b]) = cnt c (f [L3.tau a b]) := by
    intro c a b
    have e := w_cnt c (hkeep _ _ (Cong.rel _ _ (MRel.cube (τ := L3.tau) (j := 1) a b)))
    rw [show b :: List.replicate (2 * 1 + 1) a = [b] ++ [a, a, a] from rfl,
      show List.replicate (2 * 1 + 1) a ++ [L3.tau a b] = [a, a, a] ++ [L3.tau a b] from rfl,
      hadd, hadd, Z3.add_comm (cnt c (f [a, a, a])) _] at e
    exact Z3.add_rcancel _ _ _ e
  have hlet : ∀ c a, cnt c (f [a]) = cnt c (f [.F]) := by
    intro c a
    cases a with
    | F => rfl
    | B => exact hcube c .T .B
    | T => exact (hcube c .B .F).symm
  have hrep : ∀ c w, cnt c (f w) = Z3.rep (cnt c (f [.F])) w := by
    intro c w
    induction w with
    | nil => exact hnil c
    | cons a w ih => rw [show a :: w = [a] ++ w from rfl, hadd, ih, hlet c a]; rfl
  obtain ⟨u, hu⟩ := honto [.F]
  obtain ⟨u', hu'⟩ := honto [.B]
  have h1 := w_cnt .F hu
  have h2 := w_cnt .B hu
  have h3 := w_cnt .F hu'
  have h4 := w_cnt .B hu'
  rw [hrep, Z3.rep_mul] at h1 h2 h3 h4
  revert h1 h2 h3 h4
  generalize cnt .F (f [.F]) = kF
  generalize cnt .B (f [.F]) = kB
  generalize Z3.rep .c1 u = m
  generalize Z3.rep .c1 u' = m'
  cases kF <;> cases kB <;> cases m <;> cases m' <;> decide

/-- a map of strings onto `Tw` from `Q₆`: it keeps equality, carries products to products, and every string is equal
in `Tw` to an image -/
structure QHom (f : List L3 → List L3) : Prop where
  keep : ∀ u w, Cong QRel u w → Cong WRel (f u) (f w)
  mul : ∀ u v, Cong WRel (f (u ++ v)) (f u ++ f v)
  onto : ∀ w, ∃ u, Cong WRel (f u) w

/-- the same with products carried to products in the reversed order -/
structure QAnti (f : List L3 → List L3) : Prop where
  keep : ∀ u w, Cong QRel u w → Cong WRel (f u) (f w)
  mul : ∀ u v, Cong WRel (f (u ++ v)) (f v ++ f u)
  onto : ∀ w, ∃ u, Cong WRel (f u) w

/-- no map of monoids from `Q₆` onto `Tw`, so no isomorphism -/
theorem no_hom (f : List L3 → List L3) (h : QHom f) : False :=
  no_onto f (fun c u v => (w_cnt c (h.mul u v)).trans (cnt_append c (f u) (f v))) h.keep h.onto

/-- no anti-map of monoids from `Q₆` onto `Tw`, so no anti-isomorphism -/
theorem no_anti (f : List L3 → List L3) (h : QAnti f) : False :=
  no_onto f (fun c u v => ((w_cnt c (h.mul u v)).trans (cnt_append c (f v) (f u))).trans (Z3.add_comm _ _))
    h.keep h.onto

#print axioms lmap_id
#print axioms lmap_map
#print axioms lmap_append
#print axioms lmap_congr
#print axioms lmap_replicate
#print axioms llength_map
#print axioms pi_append
#print axioms chi_append
#print axioms length_chi
#print axioms conj_of
#print axioms chi_map
#print axioms chi_chi
#print axioms chi_replicate
#print axioms pi_even
#print axioms pi_odd
#print axioms m_map
#print axioms t_map
#print axioms map_pi_nil
#print axioms map_pi_cons
#print axioms m_map_pi
#print axioms t_map_pi
#print axioms m_pi
#print axioms t_pi
#print axioms chi_m_t
#print axioms chi_t_m
#print axioms chi_carries
#print axioms chi_carries_back
#print axioms t_cancel_front
#print axioms t_cancel_behind
#print axioms tau_tau
#print axioms tau_fix
#print axioms tau_quandle
#print axioms chi_q_w
#print axioms cnt_append
#print axioms w_cnt
#print axioms q_moves
#print axioms chi_not_hom
#print axioms Z3.rep_mul
#print axioms no_onto
#print axioms no_hom
#print axioms no_anti

end Tristar3.Meta
