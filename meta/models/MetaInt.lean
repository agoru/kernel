module

public import MetaLines

/-! # Metatheorems: the integers and the identities of polynomials, with no axiom

**A metatheorem**. A tool of `MetaQuat`, `MetaForm` and `MetaRank`, read with Lean's core library: a statement about
the integers, never a step of a derivation (the header of `MetaLines`).

The core library proves the laws of its integers with the axiom `propext`; here they are proved with none. `dif n m` is
the integer `n - m` of two counts; every integer is one (`dif_rep`), and the sum, the product and the opposite are read
there (`dif_add`, `dif_mul`, `dif_neg`). In `Z`: the laws of a commutative ring, the cancellation of a factor other
than 0 (`mul_cancel`), the parity as a map to the residues modulo 2 (`par_add`, `par_mul`, `par_neg`), and an even
integer other than 0 as twice an integer nearer 0 (`half`).

`Pol` is a polynomial over the integers in Horner's form, `Ex` an expression in variables, constants, sums, products
and opposites. `Ex.same`: two expressions whose difference has every coefficient 0 have one value at every value of the
variables. It is a decision by the coefficients, so an identity of polynomials is proved by its evaluation.
-/

@[expose] public section

namespace Tristar3.Meta.Rank

/-- the integer `n - m` of two counts -/
def dif : Nat → Nat → Int
  | n, 0 => Int.ofNat n
  | n, m + 1 => match n with
    | 0 => Int.negSucc m
    | n + 1 => dif n m
termination_by structural _ m => m

theorem dif_rep : ∀ i : Int, ∃ n m : Nat, i = dif n m
  | .ofNat n => ⟨n, 0, rfl⟩
  | .negSucc m => ⟨0, m + 1, rfl⟩

theorem dif_up (n m : Nat) : ∀ k : Nat, dif (n + k) (m + k) = dif n m
  | 0 => rfl
  | k + 1 => dif_up n m k

theorem dif_eq {n m n' m' : Nat} (h : n + m' = n' + m) : dif n m = dif n' m' := by
  rw [← dif_up n m m', ← dif_up n' m' m, h, Nat.add_comm m m']

theorem addCancel {a b : Nat} : ∀ {k : Nat}, a + k = b + k → a = b
  | 0, h => h
  | _ + 1, h => addCancel (Nat.succ.inj h)

theorem subNat_dif : ∀ m n : Nat, Int.subNatNat n m = dif n m
  | 0, n => by unfold Int.subNatNat; rw [Nat.zero_sub]; rfl
  | _ + 1, 0 => by unfold Int.subNatNat; rfl
  | m + 1, n + 1 => by
      have := subNat_dif m n
      unfold Int.subNatNat at this ⊢
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact this

theorem dif_add0 : ∀ l n k : Nat, dif n 0 + dif k l = dif (n + k) (0 + l)
  | 0, _, _ => rfl
  | l + 1, n, 0 => by
      show Int.subNatNat n (l + 1) = _
      rw [subNat_dif, Nat.zero_add]; rfl
  | l + 1, n, k + 1 => dif_add0 l n k

theorem dif_add1 : ∀ l m k : Nat, dif 0 (m + 1) + dif k l = dif (0 + k) (m + 1 + l)
  | 0, m, k => by
      show Int.subNatNat k (m + 1) = _
      rw [subNat_dif, Nat.zero_add, Nat.add_zero]
  | l + 1, m, 0 => by
      show Int.negSucc (m + l).succ = dif 0 (m + 1 + l + 1)
      rw [Nat.succ_add]; rfl
  | l + 1, m, k + 1 => dif_add1 l m k

theorem dif_add : ∀ m n k l : Nat, dif n m + dif k l = dif (n + k) (m + l)
  | 0, n, k, l => dif_add0 l n k
  | m + 1, 0, k, l => dif_add1 l m k
  | m + 1, n + 1, k, l => by
      rw [Nat.succ_add, Nat.succ_add]
      exact dif_add m n k l

theorem dif_nat (n m : Nat) : dif (n + m) m = Int.ofNat n := by
  have := dif_up n 0 m
  rw [Nat.zero_add] at this
  exact this

theorem dif_inj {n m n' m' : Nat} (h : dif n m = dif n' m') : n + m' = n' + m := by
  have e := congrArg (· + dif (m + m') 0) h
  have e' : dif n m + dif (m + m') 0 = dif n' m' + dif (m + m') 0 := e
  rw [dif_add, dif_add, Nat.add_zero, Nat.add_zero, Nat.add_comm m m', ← Nat.add_assoc, dif_nat,
    Nat.add_comm m' m, ← Nat.add_assoc, dif_nat] at e'
  exact Int.ofNat.inj e'

theorem dif_neg : ∀ n m : Nat, -dif n m = dif m n
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, m + 1 => dif_neg n m

theorem shuf (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm b c d]

theorem negOf : ∀ n : Nat, Int.negOfNat n = dif 0 n
  | 0 => rfl
  | _ + 1 => rfl

theorem dif_mul0 : ∀ l n k : Nat, dif n 0 * dif k l = dif (n * k) (n * l)
  | 0, _, _ => rfl
  | l + 1, n, 0 => by
      show Int.negOfNat (n * (l + 1)) = _
      rw [negOf, Nat.mul_zero]
  | l + 1, n, k + 1 => by
      rw [Nat.mul_succ, Nat.mul_succ, dif_up (n * k) (n * l)]
      exact dif_mul0 l n k

theorem dif_mul1 : ∀ l m k : Nat, dif 0 (m + 1) * dif k l = dif ((m + 1) * l) ((m + 1) * k)
  | 0, m, k => by
      show Int.negOfNat ((m + 1) * k) = _
      rw [negOf, Nat.mul_zero]
  | l + 1, m, 0 => rfl
  | l + 1, m, k + 1 => by
      rw [Nat.mul_succ, Nat.mul_succ, dif_up ((m + 1) * l) ((m + 1) * k)]
      exact dif_mul1 l m k

theorem dif_mul : ∀ m n k l : Nat, dif n m * dif k l = dif (n * k + m * l) (n * l + m * k)
  | 0, n, k, l => by
      rw [dif_mul0, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  | m + 1, 0, k, l => by
      rw [dif_mul1, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
  | m + 1, n + 1, k, l => by
      rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, shuf, shuf (n * l), Nat.add_comm l k,
        dif_up (n * k + m * l) (n * l + m * k)]
      exact dif_mul m n k l

namespace Z
theorem add_comm (x y : Int) : x + y = y + x := by
  obtain ⟨n, m, rfl⟩ := dif_rep x; obtain ⟨k, l, rfl⟩ := dif_rep y
  rw [dif_add, dif_add, Nat.add_comm n, Nat.add_comm m]
theorem add_assoc (x y z : Int) : x + y + z = x + (y + z) := by
  obtain ⟨n, m, rfl⟩ := dif_rep x; obtain ⟨k, l, rfl⟩ := dif_rep y; obtain ⟨p, q, rfl⟩ := dif_rep z
  rw [dif_add, dif_add, dif_add, dif_add, Nat.add_assoc, Nat.add_assoc]
theorem mul_comm (x y : Int) : x * y = y * x := by
  obtain ⟨n, m, rfl⟩ := dif_rep x; obtain ⟨k, l, rfl⟩ := dif_rep y
  rw [dif_mul, dif_mul, Nat.mul_comm n k, Nat.mul_comm m l, Nat.mul_comm n l, Nat.mul_comm m k, Nat.add_comm (l * n)]
theorem nmul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]
theorem radd (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]
theorem mul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  obtain ⟨n, m, rfl⟩ := dif_rep x; obtain ⟨k, l, rfl⟩ := dif_rep y; obtain ⟨p, q, rfl⟩ := dif_rep z
  rw [dif_mul, dif_mul, dif_mul, dif_mul]
  have e : ∀ a b c d e f : Nat,
      (a * c + b * d) * e + (a * d + b * c) * f = a * (c * e + d * f) + b * (c * f + d * e) := by
    intro a b c d e f
    rw [radd, radd, Nat.left_distrib, Nat.left_distrib, nmul_assoc, nmul_assoc, nmul_assoc, nmul_assoc, shuf,
      Nat.add_comm (b * (d * e))]
  rw [e, e]
theorem mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  obtain ⟨n, m, rfl⟩ := dif_rep x; obtain ⟨k, l, rfl⟩ := dif_rep y; obtain ⟨p, q, rfl⟩ := dif_rep z
  rw [dif_add, dif_mul, dif_mul, dif_mul, dif_add, Nat.left_distrib, Nat.left_distrib, Nat.left_distrib,
    Nat.left_distrib, shuf, shuf (n * l)]
theorem add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]
theorem zero_mul (x : Int) : 0 * x = 0 := by rw [mul_comm]; exact Int.mul_zero x
theorem zero_add (x : Int) : 0 + x = x := by rw [add_comm]; exact Int.add_zero x
theorem neg_eq (x : Int) : -x = (-1) * x := by
  obtain ⟨n, m, rfl⟩ := dif_rep x
  rw [dif_neg, show (-1 : Int) = dif 0 1 from rfl, dif_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add,
    Nat.mul_comm, Nat.mul_comm 1]
  show dif m n = dif (0 + m) (0 + n)
  rw [Nat.zero_add, Nat.zero_add]
theorem one_mul (x : Int) : 1 * x = x := by
  obtain ⟨n, m, rfl⟩ := dif_rep x
  rw [show (1 : Int) = dif 1 0 from rfl, dif_mul, Nat.zero_mul, Nat.zero_mul, Nat.mul_comm, Nat.mul_comm 1]
  show dif (0 + n) (0 + m) = _
  rw [Nat.zero_add, Nat.zero_add]
theorem eq_of_sub {x y : Int} (h : x + (-1) * y = 0) : x = y := by
  rw [← neg_eq] at h
  obtain ⟨n, m, rfl⟩ := dif_rep x; obtain ⟨k, l, rfl⟩ := dif_rep y
  rw [dif_neg, dif_add] at h
  have := dif_inj (n' := 0) (m' := 0) h
  apply dif_eq
  rw [Nat.zero_add] at this
  rw [show n + l = n + l + 0 from rfl, this, Nat.add_comm]

theorem nat_mul_zero : ∀ {a b : Nat}, a * b = 0 → a = 0 ∨ b = 0
  | 0, _, _ => Or.inl rfl
  | _ + 1, 0, _ => Or.inr rfl
  | a + 1, b + 1, h => Nat.noConfusion (show (a + 1) * b + a + 1 = 0 from h)

theorem mul_zero_cases : ∀ {x y : Int}, x * y = 0 → x = 0 ∨ y = 0
  | .ofNat a, .ofNat b, h => (nat_mul_zero (Int.ofNat.inj (show Int.ofNat (a * b) = Int.ofNat 0 from h))).elim
      (fun e => Or.inl (congrArg Int.ofNat e)) (fun e => Or.inr (congrArg Int.ofNat e))
  | .ofNat 0, .negSucc _, _ => Or.inl rfl
  | .ofNat (a + 1), .negSucc b, h => Int.noConfusion (show Int.negSucc ((a + 1) * b + a) = Int.ofNat 0 from h)
  | .negSucc _, .ofNat 0, _ => Or.inr rfl
  | .negSucc a, .ofNat (b + 1), h => Int.noConfusion (show Int.negSucc ((a + 1) * b + a) = Int.ofNat 0 from h)
  | .negSucc a, .negSucc b, h =>
      Nat.noConfusion (Int.ofNat.inj (show Int.ofNat ((a + 1) * b + a + 1) = Int.ofNat 0 from h))

theorem mul_cancel {c x y : Int} (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  have e : c * (x + (-1) * y) = 0 := by
    rw [mul_add, ← mul_assoc, mul_comm c (-1), mul_assoc, h, ← neg_eq]
    obtain ⟨n, m, e⟩ := dif_rep (c * y)
    rw [e, dif_neg, dif_add, Nat.add_comm m n, ← Nat.zero_add (n + m), dif_up 0 0 (n + m)]
    rfl
  exact (mul_zero_cases e).elim (fun h0 => absurd h0 hc) eq_of_sub

/-- the parity of a count, `true` at the odd ones -/
def odd : Nat → Bool
  | 0 => false
  | n + 1 => !odd n
/-- the parity of an integer -/
def par : Int → Bool
  | .ofNat n => odd n
  | .negSucc m => !odd m

theorem odd_add (n : Nat) : ∀ m : Nat, odd (n + m) = (odd n ^^ odd m)
  | 0 => by show odd n = (odd n ^^ false); cases odd n <;> rfl
  | m + 1 => by
      show (!odd (n + m)) = (odd n ^^ !odd m)
      rw [odd_add n m]; cases odd n <;> cases odd m <;> rfl
theorem odd_mul (n : Nat) : ∀ m : Nat, odd (n * m) = (odd n && odd m)
  | 0 => by show false = (odd n && false); cases odd n <;> rfl
  | m + 1 => by
      show odd (n * m + n) = (odd n && !odd m)
      rw [odd_add, odd_mul n m]; cases odd n <;> cases odd m <;> rfl
theorem par_dif : ∀ m n : Nat, par (dif n m) = (odd n ^^ odd m)
  | 0, n => by show odd n = (odd n ^^ false); cases odd n <;> rfl
  | m + 1, 0 => by show (!odd m) = (false ^^ !odd m); cases odd m <;> rfl
  | m + 1, n + 1 => by
      show par (dif n m) = (!odd n ^^ !odd m)
      rw [par_dif m n]; cases odd n <;> cases odd m <;> rfl
theorem par_add (x y : Int) : par (x + y) = (par x ^^ par y) := by
  obtain ⟨n, m, rfl⟩ := dif_rep x; obtain ⟨k, l, rfl⟩ := dif_rep y
  rw [dif_add, par_dif, par_dif, par_dif, odd_add, odd_add]
  cases odd n <;> cases odd m <;> cases odd k <;> cases odd l <;> rfl
theorem par_mul (x y : Int) : par (x * y) = (par x && par y) := by
  obtain ⟨n, m, rfl⟩ := dif_rep x; obtain ⟨k, l, rfl⟩ := dif_rep y
  rw [dif_mul, par_dif, par_dif, par_dif, odd_add, odd_add, odd_mul, odd_mul, odd_mul, odd_mul]
  cases odd n <;> cases odd m <;> cases odd k <;> cases odd l <;> rfl
theorem par_neg (x : Int) : par (-x) = par x := by
  obtain ⟨n, m, rfl⟩ := dif_rep x
  rw [dif_neg, par_dif, par_dif]; cases odd n <;> cases odd m <;> rfl

theorem half_nat : ∀ n : Nat, (odd n = false → ∃ k, n = k + k) ∧ (odd n = true → ∃ k, n = k + k + 1)
  | 0 => ⟨fun _ => ⟨0, rfl⟩, fun h => Bool.noConfusion h⟩
  | n + 1 => by
      have ih := half_nat n
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' : odd n = true := by
          have h2 : (!odd n) = false := h
          revert h2; cases odd n
          · exact fun h2 => Bool.noConfusion h2
          · exact fun _ => rfl
        obtain ⟨k, e⟩ := ih.2 h'
        exact ⟨k + 1, by show n + 1 = _; rw [e]; show k + k + 1 + 1 = k + 1 + k + 1; rw [Nat.succ_add k k]⟩
      · have h' : odd n = false := by
          have h2 : (!odd n) = true := h
          revert h2; cases odd n
          · exact fun _ => rfl
          · exact fun h2 => Bool.noConfusion h2
        obtain ⟨k, e⟩ := ih.1 h'
        exact ⟨k, by rw [e]⟩

theorem two_mul (n m : Nat) : 2 * dif n m = dif (n + n) (m + m) := by
  rw [show (2 : Int) = dif 2 0 from rfl, dif_mul, Nat.zero_mul, Nat.zero_mul, Nat.succ_mul, Nat.succ_mul,
    Nat.succ_mul, Nat.succ_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.add_zero]

/-- an even integer other than 0 is twice an integer nearer 0 -/
theorem half : ∀ x : Int, par x = false → x ≠ 0 → ∃ y : Int, x = 2 * y ∧ y.natAbs < x.natAbs
  | .ofNat n, h, h0 => by
      obtain ⟨k, e⟩ := (half_nat n).1 h
      subst e
      cases k with
      | zero => exact absurd rfl h0
      | succ k =>
        refine ⟨.ofNat (k + 1), (two_mul (k + 1) 0).symm, ?_⟩
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right (k + 1) k)) (Nat.le_refl _)
  | .negSucc n, h, _ => by
      have h' : odd n = true := by
        have h2 : (!odd n) = false := h
        revert h2; cases odd n
        · exact fun h2 => Bool.noConfusion h2
        · exact fun _ => rfl
      obtain ⟨k, e⟩ := (half_nat n).2 h'
      subst e
      refine ⟨.negSucc k, ?_, ?_⟩
      · have t := two_mul 0 (k + 1)
        rw [show k + 1 + (k + 1) = k + k + 1 + 1 by rw [Nat.succ_add]; rfl] at t
        exact t.symm
      · exact Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right k k))

/-- the integer 0 told from the others -/
def isz : Int → Bool
  | .ofNat n => n.casesOn true (fun _ => false)
  | .negSucc _ => false
theorem isz_eq : ∀ {c : Int}, isz c = true → c = 0
  | .ofNat n, e => by
      cases n with
      | zero => rfl
      | succ n => exact Bool.noConfusion e
  | .negSucc _, e => Bool.noConfusion e
end Z

/-! ## Identities of polynomials over the integers, checked by their coefficients -/

set_option genInjectivity false in
/-- a polynomial over the integers in the variables `0, 1, 2, ...`: a constant, or `a + x0 b` with the first variable not in
`a`, whose variables are counted from the next one -/
inductive Pol : Type where
  | k : Int → Pol
  | h : Pol → Pol → Pol

namespace Pol
/-- the value of a polynomial -/
def at' : Pol → (Nat → Int) → Int
  | k c, _ => c
  | h a b, r => a.at' (fun n => r (n + 1)) + r 0 * b.at' r
def addk (c : Int) : Pol → Pol
  | k d => k (c + d)
  | h a b => h (addk c a) b
def add : Pol → Pol → Pol
  | k c, q => addk c q
  | h a b, k d => h (addk d a) b
  | h a b, h a' b' => h (add a a') (add b b')
def smul (c : Int) : Pol → Pol
  | k d => k (c * d)
  | h a b => h (smul c a) (smul c b)
/-- the product with `a`, a polynomial of the later variables, where `f` is the product with `a` among them -/
def mulS (f : Pol → Pol) (a : Pol) : Pol → Pol
  | k c => h (smul c a) (k 0)
  | h a' b' => h (f a') (mulS f a b')
def mul : Pol → Pol → Pol
  | k c, q => smul c q
  | h a b, q => add (mulS (mul a) a q) (h (k 0) (mul b q))
def x : Nat → Pol
  | 0 => h (k 0) (k 1)
  | n + 1 => h (x n) (k 0)
/-- every coefficient is 0 -/
def nil : Pol → Bool
  | k c => Z.isz c
  | h a b => nil a && nil b

theorem addk_at (c : Int) : ∀ (p : Pol) (r : Nat → Int), (addk c p).at' r = c + p.at' r
  | k _, _ => rfl
  | h a b, r => by
      show (addk c a).at' _ + r 0 * b.at' r = c + (a.at' _ + r 0 * b.at' r)
      rw [addk_at c a, Z.add_assoc]
theorem shuf4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Z.add_assoc, Z.add_assoc, ← Z.add_assoc b c d, ← Z.add_assoc c b d, Z.add_comm b c]
theorem add_at : ∀ (p q : Pol) (r : Nat → Int), (add p q).at' r = p.at' r + q.at' r
  | k c, q, r => addk_at c q r
  | h a b, k d, r => by
      show (addk d a).at' _ + r 0 * b.at' r = (a.at' _ + r 0 * b.at' r) + d
      rw [addk_at d a, Z.add_assoc, Z.add_comm d]
  | h a b, h a' b', r => by
      show (add a a').at' _ + r 0 * (add b b').at' r = (a.at' _ + r 0 * b.at' r) + (a'.at' _ + r 0 * b'.at' r)
      rw [add_at a a', add_at b b', Z.mul_add, shuf4]
theorem mul_left (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Z.mul_assoc, Z.mul_comm a b, Z.mul_assoc]
theorem smul_at (c : Int) : ∀ (p : Pol) (r : Nat → Int), (smul c p).at' r = c * p.at' r
  | k _, _ => rfl
  | h a b, r => by
      show (smul c a).at' _ + r 0 * (smul c b).at' r = c * (a.at' _ + r 0 * b.at' r)
      rw [smul_at c a, smul_at c b, Z.mul_add, mul_left (r 0)]
theorem mulS_at (f : Pol → Pol) (a : Pol)
    (hf : ∀ (q : Pol) (r : Nat → Int), (f q).at' r = a.at' r * q.at' r) :
    ∀ (q : Pol) (r : Nat → Int), (mulS f a q).at' r = a.at' (fun n => r (n + 1)) * q.at' r
  | k c, r => by
      show (smul c a).at' _ + r 0 * 0 = a.at' _ * c
      rw [smul_at, Int.mul_zero, Int.add_zero, Z.mul_comm]
  | h a' b', r => by
      show (f a').at' _ + r 0 * (mulS f a b').at' r = a.at' _ * (a'.at' _ + r 0 * b'.at' r)
      rw [hf, mulS_at f a hf b', Z.mul_add, mul_left (r 0)]
theorem mul_at : ∀ (p q : Pol) (r : Nat → Int), (mul p q).at' r = p.at' r * q.at' r
  | k c, q, r => smul_at c q r
  | h a b, q, r => by
      show (add (mulS (mul a) a q) (h (k 0) (mul b q))).at' r = (a.at' _ + r 0 * b.at' r) * q.at' r
      rw [add_at, mulS_at (mul a) a (mul_at a) q]
      show a.at' _ * q.at' r + (0 + r 0 * (mul b q).at' r) = _
      rw [mul_at b q, Z.zero_add, Z.add_mul, Z.mul_assoc]
theorem x_at : ∀ (n : Nat) (r : Nat → Int), (x n).at' r = r n
  | 0, r => by
      show 0 + r 0 * 1 = r 0
      rw [Z.zero_add, Z.mul_comm, Z.one_mul]
  | n + 1, r => by
      show (x n).at' _ + r 0 * 0 = r (n + 1)
      rw [x_at n, Int.mul_zero, Int.add_zero]
theorem nil_at : ∀ (p : Pol), p.nil = true → ∀ r : Nat → Int, p.at' r = 0
  | k _, e, _ => Z.isz_eq e
  | h a b, e, r => by
      have ea : a.nil = true ∧ b.nil = true := by
        have e2 : (a.nil && b.nil) = true := e
        revert e2; cases a.nil <;> cases b.nil
        · exact fun e2 => Bool.noConfusion e2
        · exact fun e2 => Bool.noConfusion e2
        · exact fun e2 => Bool.noConfusion e2
        · exact fun _ => ⟨rfl, rfl⟩
      show a.at' _ + r 0 * b.at' r = 0
      rw [nil_at a ea.1, nil_at b ea.2, Int.mul_zero, Int.add_zero]
end Pol

set_option genInjectivity false in
/-- an expression in the variables, the constants, the sum, the product and the opposite -/
inductive Ex : Type where
  | v : Nat → Ex
  | c : Int → Ex
  | add : Ex → Ex → Ex
  | mul : Ex → Ex → Ex
  | neg : Ex → Ex

namespace Ex
instance : Add Ex := ⟨add⟩
instance : Mul Ex := ⟨mul⟩
instance : Neg Ex := ⟨neg⟩
def at' (r : Nat → Int) : Ex → Int
  | v n => r n
  | c i => i
  | add a b => a.at' r + b.at' r
  | mul a b => a.at' r * b.at' r
  | neg a => -a.at' r
def pol : Ex → Pol
  | v n => Pol.x n
  | c i => .k i
  | add a b => a.pol.add b.pol
  | mul a b => a.pol.mul b.pol
  | neg a => a.pol.smul (-1)
theorem pol_at (r : Nat → Int) : ∀ e : Ex, e.pol.at' r = e.at' r
  | v n => Pol.x_at n r
  | c _ => rfl
  | add a b => by show (a.pol.add b.pol).at' r = _; rw [Pol.add_at, pol_at r a, pol_at r b]; rfl
  | mul a b => by show (a.pol.mul b.pol).at' r = _; rw [Pol.mul_at, pol_at r a, pol_at r b]; rfl
  | neg a => by show (a.pol.smul (-1)).at' r = _; rw [Pol.smul_at, pol_at r a, ← Z.neg_eq]; rfl
/-- two expressions whose difference has no coefficient other than 0 have one value -/
theorem same (r : Nat → Int) (a b : Ex) (h : (a.pol.add (b.pol.smul (-1))).nil = true) : a.at' r = b.at' r := by
  have e := Pol.nil_at _ h r
  rw [Pol.add_at, Pol.smul_at, pol_at, pol_at] at e
  exact Z.eq_of_sub e
end Ex

/-- the values of a list, 0 past its end -/
def env : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => env l n

#print axioms dif_rep
#print axioms dif_up
#print axioms dif_eq
#print axioms addCancel
#print axioms subNat_dif
#print axioms dif_add0
#print axioms dif_add1
#print axioms dif_add
#print axioms dif_nat
#print axioms dif_inj
#print axioms dif_neg
#print axioms shuf
#print axioms negOf
#print axioms dif_mul0
#print axioms dif_mul1
#print axioms dif_mul
namespace Z
#print axioms add_comm
#print axioms add_assoc
#print axioms mul_comm
#print axioms nmul_assoc
#print axioms radd
#print axioms mul_assoc
#print axioms mul_add
#print axioms add_mul
#print axioms zero_mul
#print axioms zero_add
#print axioms neg_eq
#print axioms one_mul
#print axioms eq_of_sub
#print axioms nat_mul_zero
#print axioms mul_zero_cases
#print axioms mul_cancel
#print axioms odd_add
#print axioms odd_mul
#print axioms par_dif
#print axioms par_add
#print axioms par_mul
#print axioms par_neg
#print axioms half_nat
#print axioms two_mul
#print axioms half
#print axioms isz_eq
end Z
namespace Pol
#print axioms addk_at
#print axioms shuf4
#print axioms add_at
#print axioms mul_left
#print axioms smul_at
#print axioms mulS_at
#print axioms mul_at
#print axioms x_at
#print axioms nil_at
end Pol
namespace Ex
#print axioms pol_at
#print axioms same
end Ex

end Tristar3.Meta.Rank
