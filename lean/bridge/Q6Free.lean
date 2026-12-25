module

public import Q6Count
public import String3
public import Q6Cancel

/-!
# Bridge: `Least` at the letters is the monoid `Q6`, and the pull-back along a doubled letter and along a pair alike

**A bridge**, as `Q6Model`: Lean's core library and inductive types, facts of the model, no axiom. The string of a word
is `str` (`Path3`): its letters in order at the frame of the letters `(A, C, B)`, read as `(x, y, z)`. `Least`
(`Least3`) is the least relation on words that holds the kernel's rules; the kernel names no relation, and its theorems
read no tie at another relation. **Every statement here that names `Least` is the model's**: each reads `Least`'s leastness (it
takes `Least` as a premise and concludes something else about the words), or concludes `Least` by the model's own means
(induction on a word, a string or a relation of the model, or cases on a letter of the model). None is a theorem of the
kernel: each is the bridge's by where it is written (`DECLARATIONS.md` lists them).

**What is proved.**
- `q6_ev`: two words tied by `Least` at the letters have strings equal in `Q6`: each nesting is an equality of
  strings, each cube clause a relation of `Q6`, the pull-back along a doubled letter a cancellation of `Q6`
  (`qeq_cancel_left`, `qeq_cancel_right`).
- `qeq_twl`, `qeq_f5l` and their converses: the model is kept by the copies of the frame, which are no rules of
  the law (`Prelude3`), each read on strings (`twl c`, the twist by a letter, and `f5l`, the fifth powers:
  `Path3`): each keeps the classes of `Q6` and reflects them (a twist is its own inverse; `a^5 . a ~ x^6`, so
  `f5l s . rev s ~ x^(6n)`, and `Q6` cancels). A fact of this model alone: a model of the law need not be kept by
  `a -> a^5`.
- `nest_all`: at the letters, the nesting at every word is a chain of nestings at letters (the kernel nests at a letter
  centre alone), by the word's own recursion; `q6etie`: so the positive tie of `Tri3` is inside `Least` there.
- `qeq_tie`: two words whose strings are equal in `Q6` are tied by `Least`. A relation of `Q6` at two places of a
  string is read as a cube clause or a square (`least_F_*`, a rule of the law read at `Least`, or `least_B_*`, `least_SF_*`,
  `least_SB_*`, theorems of the kernel read there) in front of a word, after an even count of letters, or behind a word, before an even count, whichever the
  parity of the place allows; two words of one string are tied by the positive tie (`ev_etie`, `String3`), inside
  `Least` by `q6etie`.
- `q6_free`: **`Least` at the letters ties exactly the words whose strings are equal in `Q6`**, so the normal form of
  `Q6Model` reads every class of `Least` (`q6_tie_nf`), and `Least` reads back a pair of words at either end, as `Q6`
  cancels (`q6_read`, `q6_daer`).
- `c6_ev`, `p2_square`: **`Least` and the relation with the pull-back along any pair (`Q6CTie`, `Q6Cancel`) tie the same
  words at the letters**: one way at every frame (`c6_of_q6`, each rule of the law a rule of `Q6CTie`), the other way
  through `Q6`, which is cancellative. So the cut of `Path3` holds for the relation with the pull-back along any pair too
  (`c6_cut`).
- `q6_fibre`: two strings are equal in `Q6` exactly when they have one count and their states one stack and one twist
  (the state read with its squares forgotten).
- `q6tie_class_mem`, `q6tie_class_hit`: the classes of `Least` on the words of `2n + 1` letters are the states of
  `nst (2n + 1)` (`Q6Count`), so they number `ncls (2n + 1)`: `3, 27, 207, 1551, 11583` at the counts `1, 3, 5, 7,
  9`.
- `q6_len`: words tied by `Least` have one count of letters.
- `p_apart`, `cf_apart`, `nine_apart`: in `Q6`, the powers of the square are told apart by their exponent; two
  cube-free strings in one context are equal in `Q6` only when they are one string; so no word of the nine (`aab`,
  `aba`, `abb` with `ab` one of `xy`, `yz`, `zx`) is tied by `Least` to a word of the nine' (`ab` one of `yx`, `zy`,
  `xz`) in any context (the two differ in their orientation, `ori`). These are statements about the model: the kernel
  states no separation.
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## Parity of a string -/

/-- strings of even length: pairs -/
inductive EvL : List G → Prop where
  | nil : EvL []
  | two (a b : G) {r : List G} : EvL r → EvL (a :: b :: r)

theorem ev_cons_odd (a : G) {r : List G} (h : EvL r) : OddL (a :: r) := by
  induction h generalizing a with
  | nil => exact OddL.one a
  | two b c _ ih => exact OddL.two a b (ih c)

theorem odd_cons_ev (a : G) {r : List G} (h : OddL r) : EvL (a :: r) := by
  induction h generalizing a with
  | one b => exact EvL.two a b EvL.nil
  | two b c _ ih => exact EvL.two a b (ih c)

/-- every string is of even or of odd length -/
theorem parity : ∀ (l : List G), EvL l ∨ OddL l
  | [] => Or.inl EvL.nil
  | a :: r => (parity r).elim (fun h => Or.inr (ev_cons_odd a h)) (fun h => Or.inl (odd_cons_ev a h))

theorem ev_app_odd {l : List G} (h : EvL l) : ∀ {s : List G}, OddL (l ++ s) → OddL s := by
  induction h with
  | nil => exact fun k => k
  | @two a b r _ ih =>
    intro s k
    change OddL (a :: b :: (r ++ s)) at k
    cases k with
    | two _ _ k' => exact ih k'

theorem ev_app_ev {l : List G} (h : EvL l) : ∀ {s : List G}, EvL (l ++ s) → EvL s := by
  induction h with
  | nil => exact fun k => k
  | @two a b r _ ih =>
    intro s k
    change EvL (a :: b :: (r ++ s)) at k
    cases k with
    | two _ _ k' => exact ih k'

theorem odd_app_ev {l : List G} (h : OddL l) : ∀ {s : List G}, OddL (l ++ s) → EvL s := by
  induction h with
  | one a =>
    intro s k
    change OddL (a :: s) at k
    cases k with
    | one _ => exact EvL.nil
    | two _ b k' => exact odd_cons_ev b k'
  | @two a b r _ ih =>
    intro s k
    change OddL (a :: b :: (r ++ s)) at k
    cases k with
    | two _ _ k' => exact ih k'

theorem ev_app_oddR {e : List G} (h : EvL e) {r : List G} (k : OddL r) : OddL (e ++ r) := by
  induction h with
  | nil => exact k
  | two a b _ ih => exact OddL.two a b ih

theorem odd_odd_ev {p : List G} (h : OddL p) {q : List G} (k : OddL q) : EvL (p ++ q) := by
  induction h with
  | one a => exact odd_cons_ev a k
  | two a b _ ih => exact EvL.two a b ih

theorem oddL_app3 {p q r : List G} (hp : OddL p) (hq : OddL q) (hr : OddL r) : OddL (p ++ q ++ r) :=
  ev_app_oddR (odd_odd_ev hp hq) hr

/-- the string of every word has odd length -/
theorem oddL_str (u : Word) : OddL (str u) :=
  Word.rec (motive := fun u => OddL (str u)) (OddL.one .x) (OddL.one .z) (OddL.one .y)
    (fun _ _ _ hu hc hv => oddL_app3 hu hc hv) u

/-- a string of odd length has length `2n + 1` -/
theorem len_form {a : List G} (h : OddL a) : ∃ n : Nat, a.length = 2 * n + 1 := by
  induction h with
  | one _ => exact ⟨0, rfl⟩
  | @two a b r _ ih =>
    cases ih with
    | intro n e =>
      refine ⟨n + 1, ?_⟩
      show r.length + 1 + 1 = 2 * (n + 1) + 1
      rw [e]
      rfl

/-! ## Words of the frame of the letters -/

/-- every word is written from the letters -/
theorem spelled_ACB (w : Word) : Spelled Word.A Word.C Word.B w :=
  Word.rec (motive := fun w => Spelled Word.A Word.C Word.B w) (fun _ hl _ => hl _ load_x) (fun _ hl _ => hl _ load_z)
    (fun _ hl _ => hl _ load_y) (fun u c v hu hc hv Q hl ht => ht u c v (hu Q hl ht) (hc Q hl ht) (hv Q hl ht)) w

/-- the letter of a generator: `x`, `y`, `z` to `A`, `C`, `B` -/
def lw (g : G) : Word := loadW Word.A Word.C Word.B g

theorem str_lw : ∀ (g : G), str (lw g) = [g]
  | .x => rfl
  | .y => rfl
  | .z => rfl

/-- every string of odd length is the string of a word -/
theorem word_of {s : List G} (h : OddL s) : ∃ W : Word, str W = s := by
  cases ostr_of_oddL h with
  | intro t ht => exact ⟨dec Word.A Word.C Word.B t, (ev_dec frame_ACB t).2.trans ht⟩

/-- **the nesting at every word, at the letters, in `Least`**: the kernel nests at a letter alone (N);
at the frame of the letters every word is written from the letters, and the nesting at a word `[p q r]` is a
chain of nestings at `p`, `q` and `r` (by the word's own recursion) -/
theorem nest_all (c : Word) : ∀ (a b d e : Word),
    Least Word.A Word.C Word.B (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) ∧
    Least Word.A Word.C Word.B (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  Word.rec (motive := fun c => ∀ (a b d e : Word),
      Least Word.A Word.C Word.B (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) ∧
      Least Word.A Word.C Word.B (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)))
    (fun a b d e => ⟨least_N12_x a b d e, least_N23_x a b d e⟩)
    (fun a b d e => ⟨least_N12_z a b d e, least_N23_z a b d e⟩)
    (fun a b d e => ⟨least_N12_y a b d e, least_N23_y a b d e⟩)
    (fun p q r np nq nr a b d e =>
      ⟨least_trans (least_cong (least_back (np a b q r).2) (least_refl d) (least_refl e))
         (least_trans (nr a (Word.tri b p q) d e).1 (least_cong (least_refl a) (nq b p r d).1 (least_refl e))),
       least_trans (least_cong (least_refl a) (nq b p r d).2 (least_refl e))
         (least_trans (np a b (Word.tri q r d) e).2
           (least_trans (least_push (nr p q d e).2)
             (least_back (least_push (least_trans (nr p q d e).1 (nr p q d e).2)))))⟩) c

/-- the positive tie (`ETie`, `Tri3`) is inside `Least` at the letters: the nesting at every word
is `nest_all` -/
theorem q6etie {u v : Word} (h : ETie u v) : Least Word.A Word.C Word.B u v :=
  h (Least Word.A Word.C Word.B) least_refl least_meet least_cong (fun a b c d e => (nest_all c a b d e).1)
    (fun a b c d e => (nest_all c a b d e).2)

/-- two words of one string are tied by `Least` -/
theorem tie_of_str {u v : Word} (h : str u = str v) : Least Word.A Word.C Word.B u v :=
  q6etie (ev_etie frame_ACB (spelled_ACB u) (spelled_ACB v) h)

/-- a tie of `Least` carried behind an even count of letters (by induction on `EvL`) -/
theorem pre_tie {l : List G} (h : EvL l) : ∀ {X X' : Word}, Least Word.A Word.C Word.B X X' →
    ∃ W W' : Word, str W = l ++ str X ∧ str W' = l ++ str X' ∧ Least Word.A Word.C Word.B W W' := by
  induction h with
  | nil => exact fun {X X'} k => ⟨X, X', rfl, rfl, k⟩
  | @two a b r _ ih =>
    intro X X' k
    cases ih k with
    | intro W hW => cases hW with
      | intro W' kk =>
        refine ⟨Word.tri (lw a) (lw b) W, Word.tri (lw a) (lw b) W', ?_, ?_, least_push kk.2.2⟩
        · show str (lw a) ++ str (lw b) ++ str W = _
          rw [str_lw, str_lw, kk.1]
          rfl
        · show str (lw a) ++ str (lw b) ++ str W' = _
          rw [str_lw, str_lw, kk.2.1]
          rfl

/-- a tie of `Least` carried in front of an even count of letters (by induction on `EvL`) -/
theorem post_tie {r : List G} (h : EvL r) : ∀ {X X' : Word}, Least Word.A Word.C Word.B X X' →
    ∃ W W' : Word, str W = str X ++ r ∧ str W' = str X' ++ r ∧ Least Word.A Word.C Word.B W W' := by
  induction h with
  | nil => exact fun {X X'} k => ⟨X, X', (app_nil _).symm, (app_nil _).symm, k⟩
  | @two a b r _ ih =>
    intro X X' k
    cases ih (least_cong k (least_refl (lw a)) (least_refl (lw b))) with
    | intro W hW => cases hW with
      | intro W' kk =>
        refine ⟨W, W', ?_, ?_, kk.2.2⟩
        · rw [kk.1]
          show str X ++ str (lw a) ++ str (lw b) ++ r = _
          rw [str_lw, str_lw, app_assoc, app_assoc]
          rfl
        · rw [kk.2.1]
          show str X' ++ str (lw a) ++ str (lw b) ++ r = _
          rw [str_lw, str_lw, app_assoc, app_assoc]
          rfl

/-! ## The relations of `Q6` as ties of words -/

/-- the cube clause in front of a word, in `Least` (by cases on the model's letters `G`) -/
theorem front_cube (a b : G) (w : Word) :
    Least Word.A Word.C Word.B (Word.tri (lw b) (lw a) (Word.tri (lw a) (lw a) w))
      (Word.tri (lw a) (lw a) (Word.tri (lw a) (lw (G.tws a b)) w)) := by
  cases a <;> cases b
  · exact least_refl _
  · exact least_F_yxxx w
  · exact least_F_zxxx w
  · exact least_F_xyyy w
  · exact least_refl _
  · exact least_F_zyyy w
  · exact least_F_xzzz w
  · exact least_F_yzzz w
  · exact least_refl _

/-- the cube clause behind a word, in `Least` (by cases on the model's letters `G`) -/
theorem back_cube (a b : G) (w : Word) :
    Least Word.A Word.C Word.B (Word.tri (Word.tri w (lw b) (lw a)) (lw a) (lw a))
      (Word.tri (Word.tri w (lw a) (lw a)) (lw a) (lw (G.tws a b))) := by
  cases a <;> cases b
  · exact least_refl _
  · exact least_B_yxxx w
  · exact least_B_zxxx w
  · exact least_B_xyyy w
  · exact least_refl _
  · exact least_B_zyyy w
  · exact least_B_xzzz w
  · exact least_B_yzzz w
  · exact least_refl _

/-- the square in front of a word, in `Least` (by cases on the model's letters `G`; the square at
the other pairs is the kernel's, read at `Least` in `Least3`) -/
theorem front_sq (a b : G) (w : Word) :
    Least Word.A Word.C Word.B (Word.tri (lw a) (lw a) (Word.tri (lw a) (lw a) (Word.tri (lw a) (lw a) w)))
      (Word.tri (lw b) (lw b) (Word.tri (lw b) (lw b) (Word.tri (lw b) (lw b) w))) := by
  cases a <;> cases b
  · exact least_refl _
  · exact least_SF_x_y w
  · exact least_SF_x_z w
  · exact least_SF_y_x w
  · exact least_refl _
  · exact least_SF_y_z w
  · exact least_SF_z_x w
  · exact least_SF_z_y w
  · exact least_refl _

/-- the square behind a word, in `Least` (by cases on the model's letters `G`; the square at the
other pairs is the kernel's, read at `Least` in `Least3`) -/
theorem back_sq (a b : G) (w : Word) :
    Least Word.A Word.C Word.B (Word.tri (Word.tri (Word.tri w (lw a) (lw a)) (lw a) (lw a)) (lw a) (lw a))
      (Word.tri (Word.tri (Word.tri w (lw b) (lw b)) (lw b) (lw b)) (lw b) (lw b)) := by
  cases a <;> cases b
  · exact least_refl _
  · exact least_SB_x_y w
  · exact least_SB_x_z w
  · exact least_SB_y_x w
  · exact least_refl _
  · exact least_SB_y_z w
  · exact least_SB_z_x w
  · exact least_SB_z_y w
  · exact least_refl _

theorem str_front4 (a b c d : G) (w : Word) :
    str (Word.tri (lw a) (lw b) (Word.tri (lw c) (lw d) w)) = [a, b, c, d] ++ str w := by
  show str (lw a) ++ str (lw b) ++ (str (lw c) ++ str (lw d) ++ str w) = _
  rw [str_lw a, str_lw b, str_lw c, str_lw d]
  rfl

theorem str_back4 (a b c d : G) (w : Word) :
    str (Word.tri (Word.tri w (lw a) (lw b)) (lw c) (lw d)) = str w ++ [a, b, c, d] := by
  show str w ++ str (lw a) ++ str (lw b) ++ str (lw c) ++ str (lw d) = _
  rw [str_lw a, str_lw b, str_lw c, str_lw d]
  exact back4 (str w) a b c d

theorem str_front6 (a : G) (w : Word) :
    str (Word.tri (lw a) (lw a) (Word.tri (lw a) (lw a) (Word.tri (lw a) (lw a) w))) = [a, a, a, a, a, a] ++ str w := by
  show str (lw a) ++ str (lw a) ++ (str (lw a) ++ str (lw a) ++ (str (lw a) ++ str (lw a) ++ str w)) = _
  rw [str_lw a]
  rfl

theorem str_back6 (a : G) (w : Word) :
    str (Word.tri (Word.tri (Word.tri w (lw a) (lw a)) (lw a) (lw a)) (lw a) (lw a)) = str w ++ [a, a, a, a, a, a] := by
  show str w ++ str (lw a) ++ str (lw a) ++ str (lw a) ++ str (lw a) ++ str (lw a) ++ str (lw a) = _
  rw [str_lw a]
  repeat rw [app_assoc]
  rfl

theorem qrel_ev {L R : List G} (h : QRel L R) : EvL L ∧ EvL R := by
  cases h with
  | cube a b => exact ⟨.two _ _ (.two _ _ .nil), .two _ _ (.two _ _ .nil)⟩
  | sq a b => exact ⟨.two _ _ (.two _ _ (.two _ _ .nil)), .two _ _ (.two _ _ (.two _ _ .nil))⟩

/-- a relation of `Q6` in front of a word, as a tie of `Least` (by cases on `QRel`) -/
theorem front_rel {L R : List G} (h : QRel L R) (w : Word) :
    ∃ X X' : Word, str X = L ++ str w ∧ str X' = R ++ str w ∧ Least Word.A Word.C Word.B X X' := by
  cases h with
  | cube a b => exact ⟨_, _, str_front4 b a a a w, str_front4 a a a (G.tws a b) w, front_cube a b w⟩
  | sq a b => exact ⟨_, _, str_front6 a w, str_front6 b w, front_sq a b w⟩

/-- a relation of `Q6` behind a word, as a tie of `Least` (by cases on `QRel`) -/
theorem back_rel {L R : List G} (h : QRel L R) (w : Word) :
    ∃ X X' : Word, str X = str w ++ L ∧ str X' = str w ++ R ∧ Least Word.A Word.C Word.B X X' := by
  cases h with
  | cube a b => exact ⟨_, _, str_back4 b a a a w, str_back4 a a a (G.tws a b) w, back_cube a b w⟩
  | sq a b => exact ⟨_, _, str_back6 a w, str_back6 b w, back_sq a b w⟩

/-- one relation of `Q6` at two places of a string of odd length, as a tie of `Least` between two
words of those strings (by cases on `QStep`) -/
theorem qstep_tie {a b : List G} (h : QStep a b) (ha : OddL a) :
    ∃ W W' : Word, str W = a ∧ str W' = b ∧ Least Word.A Word.C Word.B W W' := by
  cases h with
  | mk l r hr =>
    have hL := qrel_ev hr
    rw [app_assoc] at ha
    cases parity l with
    | inl hl =>
      cases word_of (ev_app_odd hL.1 (ev_app_odd hl ha)) with
      | intro w hw => cases front_rel hr w with
        | intro X hX => cases hX with
          | intro X' hh => cases pre_tie hl hh.2.2 with
            | intro W hW => cases hW with
              | intro W' kk =>
                refine ⟨W, W', ?_, ?_, kk.2.2⟩
                · rw [kk.1, hh.1, hw, app_assoc]
                · rw [kk.2.1, hh.2.1, hw, app_assoc]
    | inr hl =>
      cases word_of hl with
      | intro w hw => cases back_rel hr w with
        | intro X hX => cases hX with
          | intro X' hh => cases post_tie (ev_app_ev hL.1 (odd_app_ev hl ha)) hh.2.2 with
            | intro W hW => cases hW with
              | intro W' kk =>
                refine ⟨W, W', ?_, ?_, kk.2.2⟩
                · rw [kk.1, hh.1, hw]
                · rw [kk.2.1, hh.2.1, hw]

/-! ## The tie is the monoid -/

/-- a back cube clause, `w b aaa ~ w aaa c` -/
theorem qbk (s : List G) (a b : G) :
    QEq (s ++ [b] ++ [a] ++ [a] ++ [a]) (s ++ [a] ++ [a] ++ [a] ++ [G.tws a b]) := by
  rw [back4, back4]
  have h := qfw s [] a b
  rw [app_nil, app_nil] at h
  exact h

/-- a back square, `w a^6 ~ w b^6` -/
theorem qsq_back (s : List G) (a b : G) :
    QEq (s ++ [a] ++ [a] ++ [a] ++ [a] ++ [a] ++ [a]) (s ++ [b] ++ [b] ++ [b] ++ [b] ++ [b] ++ [b]) := by
  rw [back6, back6]
  have h := qsq s [] a b
  rw [app_nil, app_nil] at h
  exact h

/-- a pair behind cancels in `Q6` -/
theorem qc_back {s s' : List G} (a b : G) (h : QEq (s ++ [a] ++ [b]) (s' ++ [a] ++ [b])) : QEq s s' := by
  rw [app_assoc, app_assoc] at h
  exact qeq_cancel_right [a, b] h

/-! ## The copies in `Q6`: each keeps the classes and reflects them

The copies of the frame, no rules of the law, on strings (`Path3`): `twl c`, the twist by the letter `c`, and
`f5l`, each letter written five times. Each is a map of the monoid's relations: a twist carries a relation to a
relation, and `f5l` carries each to a tie of `Q6`, read at the normal form. A twist is its own inverse. `f5l` is one to
one on the classes: `a^5 . a ~ x^6`, so `f5l s . rev s ~ x^(6n)`, and `Q6` cancels. -/

theorem twg_tws : ∀ (c a b : G), twg c (G.tws a b) = G.tws (twg c a) (twg c b) := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem qrel_twl (c : G) {L R : List G} (h : QRel L R) : QRel (twl c L) (twl c R) := by
  cases h with
  | cube a b =>
    show QRel [twg c b, twg c a, twg c a, twg c a] [twg c a, twg c a, twg c a, twg c (G.tws a b)]
    rw [twg_tws]
    exact QRel.cube (twg c a) (twg c b)
  | sq a b => exact QRel.sq (twg c a) (twg c b)

/-- a twist keeps the classes of `Q6` -/
theorem qeq_twl (c : G) {a b : List G} (h : QEq a b) : QEq (twl c a) (twl c b) := by
  induction h with
  | refl l => exact QEq.refl _
  | step s =>
    cases s with
    | @mk l r L R k =>
      rw [twl_app, twl_app, twl_app, twl_app]
      exact QEq.step (QStep.mk (twl c l) (twl c r) (qrel_twl c k))
  | symm _ ih => exact QEq.symm ih
  | trans _ _ ih1 ih2 => exact QEq.trans ih1 ih2

/-- a twist reflects them: it is its own inverse -/
theorem qeq_twl_back (c : G) {a b : List G} (h : QEq (twl c a) (twl c b)) : QEq a b := by
  have k := qeq_twl c h
  rw [twl_twl, twl_twl] at k
  exact k

/-- `b^5 aaa ~ aaa c^5`: five cube clauses, `c` the twist of `b` by `a` -/
theorem cube5 (a b : G) (r : List G) :
    QEq (b :: b :: b :: b :: b :: a :: a :: a :: r)
      (a :: a :: a :: G.tws a b :: G.tws a b :: G.tws a b :: G.tws a b :: G.tws a b :: r) :=
  QEq.trans (qfw [b, b, b, b] r a b) (QEq.trans (qfw [b, b, b] (G.tws a b :: r) a b)
    (QEq.trans (qfw [b, b] (G.tws a b :: G.tws a b :: r) a b)
      (QEq.trans (qfw [b] (G.tws a b :: G.tws a b :: G.tws a b :: r) a b)
        (qfw [] (G.tws a b :: G.tws a b :: G.tws a b :: G.tws a b :: r) a b))))

/-- `a^12 ~ x^12`: two squares -/
theorem a12_x (a : G) : QEq [a, a, a, a, a, a, a, a, a, a, a, a] (x6p 2) :=
  QEq.trans (qsq [] [a, a, a, a, a, a] a .x) (qsq x6 [] a .x)

/-- `a^12` commutes with every string, as the square does -/
theorem a12_pass (a : G) (w : List G) :
    QEq (w ++ [a, a, a, a, a, a, a, a, a, a, a, a]) ([a, a, a, a, a, a, a, a, a, a, a, a] ++ w) :=
  QEq.trans (qeq_left w (a12_x a)) (QEq.trans (QEq.symm (x6_central 2 w)) (qeq_right w (QEq.symm (a12_x a))))

/-- each relation of `Q6`, its letters written five times, is a tie of `Q6`: `b^5 a^15 ~ a^15 c^5` by five cube
clauses and the central `a^12`; `a^30 ~ b^30` by five squares -/
theorem qrel_f5l {L R : List G} (h : QRel L R) : QEq (f5l L) (f5l R) := by
  cases h with
  | cube a b =>
    exact QEq.trans (cube5 a b [a, a, a, a, a, a, a, a, a, a, a, a])
      (qeq_left [a, a, a] (a12_pass a [G.tws a b, G.tws a b, G.tws a b, G.tws a b, G.tws a b]))
  | sq a b =>
    exact QEq.trans (qsq [] ([a, a, a, a, a, a] ++ [a, a, a, a, a, a] ++ [a, a, a, a, a, a] ++ [a, a, a, a, a, a]) a b)
      (QEq.trans (qsq [b, b, b, b, b, b] ([a, a, a, a, a, a] ++ [a, a, a, a, a, a] ++ [a, a, a, a, a, a]) a b)
      (QEq.trans (qsq ([b, b, b, b, b, b] ++ [b, b, b, b, b, b]) ([a, a, a, a, a, a] ++ [a, a, a, a, a, a]) a b)
      (QEq.trans (qsq ([b, b, b, b, b, b] ++ [b, b, b, b, b, b] ++ [b, b, b, b, b, b]) [a, a, a, a, a, a] a b)
        (qsq ([b, b, b, b, b, b] ++ [b, b, b, b, b, b] ++ [b, b, b, b, b, b] ++ [b, b, b, b, b, b]) [] a b))))

/-- the fifth powers keep the classes of `Q6` -/
theorem qeq_f5l {a b : List G} (h : QEq a b) : QEq (f5l a) (f5l b) := by
  induction h with
  | refl l => exact QEq.refl _
  | step s =>
    cases s with
    | @mk l r L R k =>
      rw [f5l_app, f5l_app, f5l_app, f5l_app]
      exact qeq_app (qeq_app (QEq.refl (f5l l)) (qrel_f5l k)) (QEq.refl (f5l r))
  | symm _ ih => exact QEq.symm ih
  | trans _ _ ih1 ih2 => exact QEq.trans ih1 ih2

/-- `f5l s . rev s ~ x^(6n)`, `n` the length of `s`: each `a^5 . a` is a square, and the square is central -/
theorem f5l_rv : ∀ (a : List G), QEq (f5l a ++ rv a) (x6p a.length)
  | [] => QEq.refl []
  | g :: r => by
    show QEq ([g, g, g, g, g] ++ f5l r ++ (rv r ++ [g])) (x6 ++ x6p r.length)
    have e : [g, g, g, g, g] ++ f5l r ++ (rv r ++ [g]) = [g, g, g, g, g] ++ (f5l r ++ rv r ++ [g]) := by
      rw [app_assoc, app_assoc (f5l r)]
    rw [e]
    refine QEq.trans (qeq_left [g, g, g, g, g] (qeq_right [g] (f5l_rv r))) ?_
    refine QEq.trans (qeq_left [g, g, g, g, g] (x6p_pass r.length g)) ?_
    exact qsq [] (x6p r.length) g .x

theorem f5l_len : ∀ (a b : List G), (f5l a).length = (f5l b).length → a.length = b.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: r, _ :: s, h =>
    congrArg Nat.succ (f5l_len r s (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))))

/-- the fifth powers reflect the classes of `Q6` -/
theorem qeq_f5l_back {a b : List G} (h : QEq (f5l a) (f5l b)) : QEq a b := by
  have e : a.length = b.length := f5l_len a b (qeq_len h)
  have ka := f5l_rv a
  have kb := f5l_rv b
  rw [← e] at kb
  have k : QEq (f5l a ++ rv a) (f5l a ++ rv b) :=
    QEq.trans ka (QEq.trans (QEq.symm kb) (qeq_right (rv b) (QEq.symm h)))
  have r := qeq_rv (qeq_cancel_left (f5l a) k)
  rw [rv_rv, rv_rv] at r
  exact r

/-! Each copy read at the classes of `Q6`: its relation `Φ u u'` is `QEq (str u') (F (str u))`, `F` the copy on
strings. -/

theorem q_twl_act (c : G) {u u' w w' v v' : Word} (hu : QEq (str u') (twl c (str u)))
    (hw : QEq (str w') (twl c (str w))) (hv : QEq (str v') (twl c (str v))) :
    QEq (str (Word.tri u' w' v')) (twl c (str (Word.tri u w v))) := by
  rw [str_tri, str_tri, twl_app, twl_app]
  exact qeq_app (qeq_app hu hw) hv

theorem q_twl_pf (c : G) {u v u' v' : Word} (h : QEq (str u) (str v)) (hu : QEq (str u') (twl c (str u)))
    (hv : QEq (str v') (twl c (str v))) : QEq (str u') (str v') :=
  QEq.trans hu (QEq.trans (qeq_twl c h) (QEq.symm hv))

theorem q_twl_pb (c : G) {u v u' v' : Word} (hu : QEq (str u') (twl c (str u))) (hv : QEq (str v') (twl c (str v)))
    (h : QEq (str u') (str v')) : QEq (str u) (str v) :=
  qeq_twl_back c (QEq.trans (QEq.symm hu) (QEq.trans h hv))

theorem q_twl_sat (c : G) {u u' u'' : Word} (hu : QEq (str u') (twl c (str u)))
    (hu' : QEq (str u'') (twl c (str u))) : QEq (str u') (str u'') :=
  QEq.trans hu (QEq.symm hu')

theorem q_f5l_act {u u' w w' v v' : Word} (hu : QEq (str u') (f5l (str u))) (hw : QEq (str w') (f5l (str w)))
    (hv : QEq (str v') (f5l (str v))) : QEq (str (Word.tri u' w' v')) (f5l (str (Word.tri u w v))) := by
  rw [str_tri, str_tri, f5l_app, f5l_app]
  exact qeq_app (qeq_app hu hw) hv

theorem q_f5l_pf {u v u' v' : Word} (h : QEq (str u) (str v)) (hu : QEq (str u') (f5l (str u)))
    (hv : QEq (str v') (f5l (str v))) : QEq (str u') (str v') :=
  QEq.trans hu (QEq.trans (qeq_f5l h) (QEq.symm hv))

theorem q_f5l_pb {u v u' v' : Word} (hu : QEq (str u') (f5l (str u))) (hv : QEq (str v') (f5l (str v)))
    (h : QEq (str u') (str v')) : QEq (str u) (str v) :=
  qeq_f5l_back (QEq.trans (QEq.symm hu) (QEq.trans h hv))

theorem q_f5l_sat {u u' u'' : Word} (hu : QEq (str u') (f5l (str u))) (hu' : QEq (str u'') (f5l (str u))) :
    QEq (str u') (str u'') :=
  QEq.trans hu (QEq.symm hu')

/-- **words tied by `Least` at the letters have strings equal in `Q6`**: each nesting is an equality
of strings, each cube clause and the square at each pair of letters a relation of `Q6` -/
theorem q6_ev {u v : Word} (h : Least Word.A Word.C Word.B u v) : QEq (str u) (str v) :=
  h (fun u v => QEq (str u) (str v)) (fun w => QEq.refl (str w))
    (fun hs hc => QEq.trans (QEq.symm hs) hc)
    (fun hu hc hv => qeq_app (qeq_app hu hc) hv)
    (fun a b d e => qeq_of_eq (n12_fst (str a) (str b) (str Word.A) (str d) (str e)))
    (fun a b d e => qeq_of_eq (n12_fst (str a) (str b) (str Word.C) (str d) (str e)))
    (fun a b d e => qeq_of_eq (n12_fst (str a) (str b) (str Word.B) (str d) (str e)))
    (fun a b d e => qeq_of_eq (n23_fst (str a) (str b) (str Word.A) (str d) (str e)))
    (fun a b d e => qeq_of_eq (n23_fst (str a) (str b) (str Word.C) (str d) (str e)))
    (fun a b d e => qeq_of_eq (n23_fst (str a) (str b) (str Word.B) (str d) (str e)))
    (fun w => qfw [] (str w) .x .y) (fun w => qfw [] (str w) .x .z) (fun w => qfw [] (str w) .y .x)
    (fun w => qfw [] (str w) .y .z) (fun w => qfw [] (str w) .z .x) (fun w => qfw [] (str w) .z .y)
    (fun hab => qeq_cancel_left [.x, .x] hab) (fun hab => qeq_cancel_left [.y, .y] hab)
    (fun hab => qeq_cancel_left [.z, .z] hab)
    (fun hab => qc_back .x .x hab) (fun hab => qc_back .y .y hab) (fun hab => qc_back .z .z hab)

/-- **words tied by the cube law with cancellation of a pair (`Q6CTie`, `Q6Cancel`) at the letters have strings
equal in `Q6`**: the clauses are relations of `Q6`, and the cancellation of a pair holds in `Q6` (`qeq_cancel_left`,
`qeq_cancel_right`) -/
theorem c6_ev {u v : Word} (h : Q6CTie Word.A Word.C Word.B u v) : QEq (str u) (str v) :=
  h (fun u v => QEq (str u) (str v)) (fun w => QEq.refl (str w))
    (fun hs hc => QEq.trans (QEq.symm hs) hc)
    (fun hu hc hv => qeq_app (qeq_app hu hc) hv)
    (fun a b c d e => qeq_of_eq (n12_fst (str a) (str b) (str c) (str d) (str e)))
    (fun a b c d e => qeq_of_eq (n23_fst (str a) (str b) (str c) (str d) (str e)))
    (fun w => qfw [] (str w) .x .y) (fun w => qfw [] (str w) .x .z) (fun w => qfw [] (str w) .y .x)
    (fun w => qfw [] (str w) .y .z) (fun w => qfw [] (str w) .z .x) (fun w => qfw [] (str w) .z .y)
    (fun w => qbk (str w) .x .y) (fun w => qbk (str w) .x .z) (fun w => qbk (str w) .y .x)
    (fun w => qbk (str w) .y .z) (fun w => qbk (str w) .z .x) (fun w => qbk (str w) .z .y)
    (fun hab => qeq_cancel_left [.x, .x] hab)
    (fun hab => qeq_cancel_left [.x, .y] hab)
    (fun hab => qeq_cancel_left [.x, .z] hab)
    (fun hab => qeq_cancel_left [.y, .x] hab)
    (fun hab => qeq_cancel_left [.y, .y] hab)
    (fun hab => qeq_cancel_left [.y, .z] hab)
    (fun hab => qeq_cancel_left [.z, .x] hab)
    (fun hab => qeq_cancel_left [.z, .y] hab)
    (fun hab => qeq_cancel_left [.z, .z] hab)
    (fun hab => qc_back .x .x hab)
    (fun hab => qc_back .x .y hab)
    (fun hab => qc_back .x .z hab)
    (fun hab => qc_back .y .x hab)
    (fun hab => qc_back .y .y hab)
    (fun hab => qc_back .y .z hab)
    (fun hab => qc_back .z .x hab)
    (fun hab => qc_back .z .y hab)
    (fun hab => qc_back .z .z hab)

/-- **words whose strings are equal in `Q6` are tied by `Least` at the letters** (by induction on
`QEq`) -/
theorem qeq_tie {a b : List G} (h : QEq a b) :
    ∀ (U V : Word), str U = a → str V = b → Least Word.A Word.C Word.B U V := by
  induction h with
  | refl l => exact fun U V hU hV => tie_of_str (hU.trans hV.symm)
  | step s =>
    intro U V hU hV
    cases qstep_tie s (hU ▸ oddL_str U) with
    | intro W hW => cases hW with
      | intro W' kk =>
        exact least_trans (tie_of_str (hU.trans kk.1.symm)) (least_trans kk.2.2 (tie_of_str (kk.2.1.trans hV.symm)))
  | symm _ ih => exact fun U V hU hV => least_back (ih V U hV hU)
  | @trans a b c hab _ ih1 ih2 =>
    intro U V hU hV
    cases len_form (hU ▸ oddL_str U) with
    | intro n e =>
      cases word_of (oddL_of_len n ((qeq_len hab).symm.trans e)) with
      | intro W hW => exact least_trans (ih1 U W hU hW) (ih2 W V hW hV)

/-- **`Least` at the letters ties exactly the words whose strings are equal in `Q6`**,
the monoid of the cube clauses and the square, with no cancellation as a relation of it -/
theorem q6_free {u v : Word} : Least Word.A Word.C Word.B u v ↔ QEq (str u) (str v) :=
  ⟨q6_ev, fun h => qeq_tie h u v rfl rfl⟩

/-- the classes of `Least` at the letters are read by the normal form -/
theorem q6_tie_nf {u v : Word} : Least Word.A Word.C Word.B u v ↔ qnf (str u) = qnf (str v) :=
  Iff.trans q6_free qeq_iff_nf

/-- **`Least` reads back a pair of words in front, at the letters**: `Q6` cancels on the left -/
theorem q6_read {a b u v : Word} (h : Least Word.A Word.C Word.B (Word.tri a b u) (Word.tri a b v)) :
    Least Word.A Word.C Word.B u v := by
  have k := q6_ev h
  change QEq (str a ++ str b ++ str u) (str a ++ str b ++ str v) at k
  exact q6_free.2 (qeq_cancel_left (str a ++ str b) k)

/-- **`Least` reads back a pair of words behind, at the letters**: `Q6` cancels on the right -/
theorem q6_daer {a b u v : Word} (h : Least Word.A Word.C Word.B (Word.tri u a b) (Word.tri v a b)) :
    Least Word.A Word.C Word.B u v := by
  have k := q6_ev h
  change QEq (str u ++ str a ++ str b) (str v ++ str a ++ str b) at k
  rw [app_assoc, app_assoc] at k
  exact q6_free.2 (qeq_cancel_right (str a ++ str b) k)

/-- **the pull-back along a doubled letter and along any pair tie the same words at the letters**: `Least`
is inside the relation with the pull-back along any pair at every frame (`c6_of_q6`, `Q6Cancel`), and the converse
holds at the letters because `Q6`, the monoid of the cube clauses and the square, is cancellative -/
theorem p2_square {u v : Word} : Q6CTie Word.A Word.C Word.B u v ↔ Least Word.A Word.C Word.B u v :=
  ⟨fun h => q6_free.2 (c6_ev h), c6_of_q6⟩

/-- the cut of the relation with cancellation: `q6_cut` read through `p2_square` -/
theorem c6_cut {u v : Word} (h : Q6CTie Word.A Word.C Word.B u v) : Inv (str u) (str v) := q6_cut (p2_square.1 h)

/-- words tied by `Least` have one count of letters -/
theorem q6_len {u v : Word} (h : Least Word.A Word.C Word.B u v) : (str u).length = (str v).length :=
  qeq_len (q6_ev h)

theorem x6p_len_inj : ∀ {m n : Nat}, (x6p m).length = (x6p n).length → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | m + 1, n + 1, h => by
    have e : ∀ k : Nat, (x6p (k + 1)).length = (x6p k).length + 6 := fun k => by
      show (x6 ++ x6p k).length = _
      rw [len_app]
      exact Nat.add_comm _ _
    rw [e m, e n] at h
    exact congrArg Nat.succ (x6p_len_inj (add_cancel_r 6 h))

/-- **the fibre shape**: two strings are equal in `Q6` exactly when they have one count and their states have one
stack and one twist (the reading of the state with its squares forgotten) -/
theorem q6_fibre {u v : List G} :
    QEq u v ↔ u.length = v.length ∧ (qnf u).s = (qnf v).s ∧ (qnf u).q = (qnf v).q := by
  refine ⟨fun h => ⟨qeq_len h, st_s (qeq_iff_nf.1 h), st_q (qeq_iff_nf.1 h)⟩, fun h => qeq_iff_nf.2 ?_⟩
  refine st_eq h.2.1 h.2.2 (x6p_len_inj ?_)
  have a : (nw (qnf u)).length = (nw (qnf v)).length :=
    (qeq_len (qeq_nf u)).symm.trans (h.1.trans (qeq_len (qeq_nf v)))
  change (rv (qnf u).s ++ x6p (qnf u).m ++ bw (qnf u).q).length
    = (rv (qnf v).s ++ x6p (qnf v).m ++ bw (qnf v).q).length at a
  rw [len_app, len_app, len_app, len_app, ← h.2.1, ← h.2.2] at a
  have e3 := add_cancel_r _ a
  rw [Nat.add_comm (rv _).length, Nat.add_comm (rv _).length] at e3
  exact add_cancel_r _ e3

/-! ## The classes of the tie at every count -/

/-- the state of a word of `n` letters is in `nst n` -/
theorem q6tie_class_mem (u : Word) : qnf (str u) ∈ nst (str u).length := q6class_mem (str u)

/-- every state of `nst (2n + 1)` is the state of a word of `2n + 1` letters -/
theorem q6tie_class_hit (n : Nat) {σ : St} (h : σ ∈ nst (2 * n + 1)) :
    ∃ W : Word, (str W).length = 2 * n + 1 ∧ qnf (str W) = σ := by
  have k := q6class_hit (2 * n + 1) h
  cases word_of (oddL_of_len n k.1) with
  | intro W hW => exact ⟨W, by rw [hW]; exact k.1, by rw [hW]; exact k.2⟩

/-! ## What the model tells apart -/

/-- the powers of the square are told apart by their exponent -/
theorem p_apart {i j : Nat} (h : QEq (x6p i) (x6p j)) : i = j := by
  have e := qeq_iff_nf.1 h
  have ei : qnf (x6p i) = ⟨[], .e, 0 + i⟩ := run_x6p [] .e rfl 0 i
  have ej : qnf (x6p j) = ⟨[], .e, 0 + j⟩ := run_x6p [] .e rfl 0 j
  have m := st_m (ei.symm.trans (e.trans ej))
  rw [Nat.zero_add, Nat.zero_add] at m
  exact m

/-- two strings whose reverses are cube-free are equal in `Q6` only when they are one string -/
theorem cf_eq {u v : List G} (hu : cf (rv u) = true) (hv : cf (rv v) = true) (h : QEq u v) : u = v := by
  have e := qeq_iff_nf.1 h
  have eu : qnf u = ⟨rv u, .e, 0⟩ := by
    show run start u = _
    have k := run_rv (rv u) hu
    rw [rv_rv] at k
    exact k
  have ev : qnf v = ⟨rv v, .e, 0⟩ := by
    show run start v = _
    have k := run_rv (rv v) hv
    rw [rv_rv] at k
    exact k
  have k := st_s (eu.symm.trans (e.trans ev))
  have k' := congrArg rv k
  rw [rv_rv, rv_rv] at k'
  exact k'

/-- **in one context, two cube-free strings are equal in `Q6` only when they are one string** -/
theorem cf_apart {p s u v : List G} (hu : cf (rv u) = true) (hv : cf (rv v) = true) (h : QEq (p ++ u ++ s) (p ++ v ++ s)) :
    u = v := by
  rw [app_assoc, app_assoc] at h
  exact cf_eq hu hv (qeq_cancel_right s (qeq_cancel_left p h))

/-- the nine: `aab`, `aba`, `abb` with `ab` one of `xy`, `yz`, `zx` -/
def nine : List (List G) :=
  [[.x, .x, .y], [.x, .y, .x], [.x, .y, .y], [.y, .y, .z], [.y, .z, .y], [.y, .z, .z], [.z, .z, .x], [.z, .x, .z],
    [.z, .x, .x]]

/-- the nine': `aab`, `aba`, `abb` with `ab` one of `yx`, `zy`, `xz` -/
def nine' : List (List G) :=
  [[.y, .y, .x], [.y, .x, .y], [.y, .x, .x], [.z, .z, .y], [.z, .y, .z], [.z, .y, .y], [.x, .x, .z], [.x, .z, .x],
    [.x, .z, .z]]

/-- the pair of a word of three letters with two letters: `true` when it is one of `xy`, `yz`, `zx` -/
def G.pos : G → G → Bool
  | .x, .x => false
  | .x, .y => true
  | .x, .z => false
  | .y, .x => false
  | .y, .y => false
  | .y, .z => true
  | .z, .x => true
  | .z, .y => false
  | .z, .z => false

/-- the orientation of a word of three letters: its first letter and the first letter that differs from it -/
def ori : List G → Bool
  | [] => false
  | [_] => false
  | [_, _] => false
  | p :: q :: r :: _ => cond (G.same p q) (G.pos p r) (G.pos p q)

theorem nine_cf {u : List G} (h : u ∈ nine) : cf (rv u) = true := by
  unfold nine at h
  repeat (cases h; rfl; rename_i h)
  cases h

theorem nine'_cf {u : List G} (h : u ∈ nine') : cf (rv u) = true := by
  unfold nine' at h
  repeat (cases h; rfl; rename_i h)
  cases h

theorem nine_ori {u : List G} (h : u ∈ nine) : ori u = true := by
  unfold nine at h
  repeat (cases h; rfl; rename_i h)
  cases h

theorem nine'_ori {u : List G} (h : u ∈ nine') : ori u = false := by
  unfold nine' at h
  repeat (cases h; rfl; rename_i h)
  cases h

/-- **no word of the nine is tied to a word of the nine', in any context**: words whose strings are a
word of the nine and a word of the nine' with one string before and one behind are never tied by `Least` at the
letters -/
theorem nine_apart {U V : Word} {p s u v : List G} (hu : u ∈ nine) (hv : v ∈ nine') (hU : str U = p ++ u ++ s)
    (hV : str V = p ++ v ++ s) (h : Least Word.A Word.C Word.B U V) : False := by
  have k := q6_ev h
  rw [hU, hV] at k
  have e := cf_apart (nine_cf hu) (nine'_cf hv) k
  have o := (nine_ori hu).symm.trans (e ▸ nine'_ori hv)
  exact Bool.noConfusion o

#print axioms ev_cons_odd
#print axioms odd_cons_ev
#print axioms parity
#print axioms ev_app_odd
#print axioms ev_app_ev
#print axioms odd_app_ev
#print axioms ev_app_oddR
#print axioms odd_odd_ev
#print axioms oddL_app3
#print axioms oddL_str
#print axioms len_form
#print axioms spelled_ACB
#print axioms str_lw
#print axioms word_of
#print axioms nest_all
#print axioms q6etie
#print axioms tie_of_str
#print axioms pre_tie
#print axioms post_tie
#print axioms front_cube
#print axioms back_cube
#print axioms front_sq
#print axioms back_sq
#print axioms str_front4
#print axioms str_back4
#print axioms str_front6
#print axioms str_back6
#print axioms qrel_ev
#print axioms front_rel
#print axioms back_rel
#print axioms qstep_tie
#print axioms qbk
#print axioms qsq_back
#print axioms qc_back
#print axioms twg_tws
#print axioms qrel_twl
#print axioms qeq_twl
#print axioms qeq_twl_back
#print axioms cube5
#print axioms a12_x
#print axioms a12_pass
#print axioms qrel_f5l
#print axioms qeq_f5l
#print axioms f5l_rv
#print axioms f5l_len
#print axioms qeq_f5l_back
#print axioms q_twl_act
#print axioms q_twl_pf
#print axioms q_twl_pb
#print axioms q_twl_sat
#print axioms q_f5l_act
#print axioms q_f5l_pf
#print axioms q_f5l_pb
#print axioms q_f5l_sat
#print axioms q6_ev
#print axioms c6_ev
#print axioms qeq_tie
#print axioms q6_free
#print axioms q6_tie_nf
#print axioms q6_read
#print axioms q6_daer
#print axioms p2_square
#print axioms c6_cut
#print axioms q6_len
#print axioms x6p_len_inj
#print axioms q6_fibre
#print axioms q6tie_class_mem
#print axioms q6tie_class_hit
#print axioms p_apart
#print axioms cf_eq
#print axioms cf_apart
#print axioms nine_cf
#print axioms nine'_cf
#print axioms nine_ori
#print axioms nine'_ori
#print axioms nine_apart

end Tristar3.Bridge
