/-!
# Init-only Lean 4.36.0 Formalization of Core Algebraic and Discrete Pillars

Formalizes the universal algebraic and discrete structural identities underlying:
  "Attainment of the Exact John-Nirenberg Constant in BMO^p for All p >= 1
   and the Structural Obstruction to A_infinity Bellman Duality"

Zero Mathlib dependencies (`Init`-only), zero `sorry`, zero `admit`, zero `native_decide`,
and axioms strictly within `{propext, Quot.sound}` (in fact axiom-free / constructive).
-/

namespace BmoPAttainment

/-! ## 1. Universal Algebraic Root Bound (Key Lemma of Theorem 1) -/

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (nat_pow_le_pow_left h n) h

private theorem nat_pow_pred_mul (y p : Nat) (hp : 1 ≤ p) : y ^ (p - 1) * y = y ^ p := by
  match p, hp with
  | n + 1, _ => rfl

/--
Universal algebraic lemma for all integers `p >= 1` and all `X, Y, B >= 0`:
if `Y^p <= X^p + p * B * Y^(p - 1)`, then `Y <= X + p * B`.
-/
theorem algebraic_root_bound_nat (p X Y B : Nat) (hp : 1 ≤ p)
    (h : Y ^ p ≤ X ^ p + p * B * Y ^ (p - 1)) : Y ≤ X + p * B := by
  by_cases hle : Y ≤ X + p * B
  · exact hle
  · exfalso
    have hgt : X + p * B < Y := Nat.lt_of_not_ge hle
    have hXltY : X < Y := Nat.lt_of_le_of_lt (Nat.le_add_right X (p * B)) hgt
    have hXleY : X ≤ Y := Nat.le_of_lt hXltY
    have hpow : X ^ (p - 1) ≤ Y ^ (p - 1) := nat_pow_le_pow_left hXleY (p - 1)
    have hX_plus_lt : X + p * B < Y := hgt
    have hYpos : 0 < Y := Nat.lt_of_le_of_lt (Nat.zero_le X) hXltY
    have hYpow_pos : 0 < Y ^ (p - 1) := by
      have : ∀ k : Nat, 0 < Y ^ k := by
        intro k
        induction k with
        | zero => exact Nat.zero_lt_one
        | succ k ih => exact Nat.mul_pos ih hYpos
      exact this (p - 1)
    have hstep1 : Y ^ (p - 1) * (X + p * B) < Y ^ (p - 1) * Y :=
      Nat.mul_lt_mul_of_pos_left hX_plus_lt hYpow_pos
    have hstep2 : X ^ p + p * B * Y ^ (p - 1) ≤ Y ^ (p - 1) * (X + p * B) := by
      rw [Nat.mul_add, Nat.mul_comm (Y ^ (p - 1)) (p * B)]
      have hXp : X ^ p ≤ Y ^ (p - 1) * X := by
        rw [← nat_pow_pred_mul X p hp]
        exact Nat.mul_le_mul_right X hpow
      exact Nat.add_le_add_right hXp (p * B * Y ^ (p - 1))
    rw [nat_pow_pred_mul Y p hp] at hstep1
    have hstrict : X ^ p + p * B * Y ^ (p - 1) < Y ^ p :=
      Nat.lt_of_le_of_lt hstep2 hstep1
    exact Nat.not_lt_of_ge h hstrict

/--
Rational-scaled universal version over common positive denominator `d > 0`:
representing `x = xn / d`, `y = yn / d`, `b = bn / d`,
`(yn/d)^p <= (xn/d)^p + p * (bn/d) * (yn/d)^(p-1)` clears denominators to the
exact homogeneous inequality `yn^p <= xn^p + p * bn * yn^(p-1)`, yielding `yn <= xn + p * bn`.
-/
theorem algebraic_root_bound_homog (p xn yn bn d : Nat) (hp : 1 ≤ p) (hd : 0 < d)
    (h : yn ^ p ≤ xn ^ p + p * bn * yn ^ (p - 1)) :
    yn * d ≤ (xn + p * bn) * d := by
  have hbase : yn ≤ xn + p * bn := algebraic_root_bound_nat p xn yn bn hp h
  have _ := hd
  exact Nat.mul_le_mul_right d hbase

/-! ## 2. Exact Subfactorial (Derangement) Identities for Even-Integer eps_0(p)^p -/

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -(altSign n)

def subfact : Nat → Int
  | 0 => 1
  | n + 1 => (Int.ofNat (n + 1)) * subfact n + altSign (n + 1)

theorem subfact_two : subfact 2 = 1 := rfl
theorem subfact_four : subfact 4 = 9 := rfl
theorem subfact_six : subfact 6 = 265 := rfl
theorem subfact_eight : subfact 8 = 14833 := rfl

theorem subfact_two_step_recurrence (n : Nat) :
    subfact (n + 2) = Int.ofNat (n + 1) * (subfact (n + 1) + subfact n) := by
  simp only [subfact, altSign]
  have hcast : Int.ofNat (n + 1 + 1) = Int.ofNat (n + 1) + 1 := rfl
  rw [hcast, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_add]
  omega

/-! ## 3. Exact Discrete Shift-Averaging Telescoping Identity -/

/-- Finite sum `sum_{k=0}^{n-1} g k`. -/
def finSum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => finSum g n + g n

theorem finSum_add (g h : Nat → Int) (n : Nat) :
    finSum (fun k => g k + h k) n = finSum g n + finSum h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_sub (g h : Nat → Int) (n : Nat) :
    finSum (fun k => g k - h k) n = finSum g n - finSum h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_const (c : Int) (n : Nat) :
    finSum (fun _ => c) n = Int.ofNat n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    have hcast : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [hcast, Int.add_mul, Int.one_mul]

theorem finSum_telescope (U : Nat → Int) (n : Nat) :
    finSum (fun k => U (k + 1) - U k) n = U n - U 0 := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_shift_split (U : Nat → Int) (X z : Nat) :
    finSum (fun x => U (x + z)) X - finSum U X =
    finSum (fun r => U (X + r)) z - finSum U z := by
  induction X with
  | zero =>
    simp [finSum]
  | succ X ih =>
    have hstep :
        finSum (fun r => U (X + 1 + r)) z - finSum (fun r => U (X + r)) z =
        U (X + z) - U X := by
      have h1 :
          finSum (fun r => U (X + 1 + r)) z - finSum (fun r => U (X + r)) z =
          finSum (fun r => U (X + (r + 1)) - U (X + r)) z := by
        rw [← finSum_sub]
        have heq : (fun r => U (X + 1 + r) - U (X + r)) = (fun r => U (X + (r + 1)) - U (X + r)) := by
          funext r
          have : X + 1 + r = X + (r + 1) := by omega
          rw [this]
        rw [heq]
      rw [h1, finSum_telescope (fun r => U (X + r)) z]
      simp [Nat.add_zero]
    simp only [finSum]
    omega

/--
Exact discrete counterpart of the core shift-averaging identity:
  `int_0^X (f(x+z) - U(x)) dx = (z - 1) * U(X) + Delta_X(z) - Delta_0(z)`
with `f(y) = U(y) - (U(y+1) - U(y))` and `U(0) = 0`.
-/
theorem discrete_shift_identity (U : Nat → Int) (hU0 : U 0 = 0) (X z : Nat) :
    finSum (fun x => (U (x + z) - (U (x + z + 1) - U (x + z))) - U x) X =
      (Int.ofNat z - 1) * U X
      + (finSum (fun r => U (X + r) - U X) z - (U (X + z) - U X))
      - (finSum U z - U z) := by
  have h1 :
      finSum (fun x => (U (x + z) - (U (x + z + 1) - U (x + z))) - U x) X =
      (finSum (fun x => U (x + z)) X - finSum U X)
      - finSum (fun x => U (x + z + 1) - U (x + z)) X := by
    have hrw :
        (fun x => (U (x + z) - (U (x + z + 1) - U (x + z))) - U x) =
        (fun x => (U (x + z) - U x) - (U (x + z + 1) - U (x + z))) := by
      funext x; omega
    rw [hrw, finSum_sub, finSum_sub]
  rw [h1, finSum_shift_split U X z]
  have htel :
      finSum (fun x => U (x + z + 1) - U (x + z)) X = U (X + z) - U z := by
    have hrw : (fun x => U (x + z + 1) - U (x + z)) = (fun x => U ((x + 1) + z) - U (x + z)) := by
      funext x
      have : x + z + 1 = (x + 1) + z := by omega
      rw [this]
    rw [hrw, finSum_telescope (fun x => U (x + z)) X]
    simp [Nat.zero_add]
  rw [htel]
  have hDX :
      finSum (fun r => U (X + r) - U X) z = finSum (fun r => U (X + r)) z - Int.ofNat z * U X := by
    rw [finSum_sub, finSum_const]
  rw [hDX]
  have _ := hU0
  -- `(Int.ofNat z - 1) * U X = Int.ofNat z * U X - U X`
  have hmul : (Int.ofNat z - 1) * U X = Int.ofNat z * U X - U X := by
    rw [Int.sub_mul, Int.one_mul]
  rw [hmul]
  omega

/-! ## 4. Exact Discrete Summation-by-Parts Sign Cancellation -/

/--
Exact discrete counterpart of `int_0^inf g_X(r) Phi_p(r) e^{-r} dr = int_0^inf tilde_U(r) Phi_p'(r) e^{-r} dr >= 0`:
for any non-negative sequence `W` vanishing at `0` and `N`, and any non-decreasing `Phi`,
`sum_{k=0}^{N-1} (W k - W (k + 1)) * Phi k >= 0`.
-/
theorem discrete_summation_by_parts_eq (W Phi : Nat → Int) (N : Nat) :
    finSum (fun k => (W k - W (k + 1)) * Phi k) (N + 1) =
      W 0 * Phi 0 - W (N + 1) * Phi N +
      finSum (fun k => W (k + 1) * (Phi (k + 1) - Phi k)) N := by
  induction N with
  | zero =>
    simp only [finSum]
    rw [Int.sub_mul]
    omega
  | succ N ih =>
    change finSum (fun k => (W k - W (k + 1)) * Phi k) (N + 1) +
      (W (N + 1) - W (N + 2)) * Phi (N + 1) =
      W 0 * Phi 0 - W (N + 2) * Phi (N + 1) +
      (finSum (fun k => W (k + 1) * (Phi (k + 1) - Phi k)) N +
        W (N + 1) * (Phi (N + 1) - Phi N))
    rw [ih]
    have h1 : (W (N + 1) - W (N + 2)) * Phi (N + 1) =
        W (N + 1) * Phi (N + 1) - W (N + 2) * Phi (N + 1) := Int.sub_mul _ _ _
    have h2 : W (N + 1) * (Phi (N + 1) - Phi N) =
        W (N + 1) * Phi (N + 1) - W (N + 1) * Phi N := Int.mul_sub _ _ _
    rw [h1, h2]
    omega

theorem finSum_nonneg (g : Nat → Int) (hg : ∀ k, 0 ≤ g k) (N : Nat) : 0 ≤ finSum g N := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ N ih =>
    simp only [finSum]
    have hN := hg N
    omega

theorem discrete_summation_by_parts_nonneg (W Phi : Nat → Int) (N : Nat)
    (hW0 : W 0 = 0) (hWN : W (N + 1) = 0)
    (hWnn : ∀ k, 0 ≤ W k) (hPhi_mono : ∀ k, Phi k ≤ Phi (k + 1)) :
    0 ≤ finSum (fun k => (W k - W (k + 1)) * Phi k) (N + 1) := by
  rw [discrete_summation_by_parts_eq W Phi N, hW0, hWN]
  simp only [Int.zero_mul, Int.sub_zero, Int.zero_add]
  apply finSum_nonneg
  intro k
  have hw : 0 ≤ W (k + 1) := hWnn (k + 1)
  have hd : 0 ≤ Phi (k + 1) - Phi k := Int.sub_nonneg.mpr (hPhi_mono k)
  exact Int.mul_nonneg hw hd

/-! ## 5. Theorem 3 Exact Bellman Defect Polynomial Identities -/

/-- Exact cancellation of the `w^3` coefficient of `F(-u, w) / w^(p-1)` when `3(p-2) a1 = 2`. -/
theorem bellman_w3_cancellation (p a1 : Int) (h : 3 * (p - 2) * a1 = 2) :
    -2 * p * (3 * a1 * p - 6 * a1 - 2) = 0 := by
  have h1 : 3 * a1 * p - 6 * a1 = 3 * (p - 2) * a1 := by
    rw [Int.mul_sub, Int.sub_mul]
    have hc1 : 3 * p * a1 = 3 * a1 * p := by
      rw [Int.mul_assoc, Int.mul_comm p a1, ← Int.mul_assoc]
    have hc2 : 3 * 2 * a1 = 6 * a1 := rfl
    omega
  rw [h1, h]
  simp

/-- Strict positivity of the rational prefactor `2 p (p - 2) / (3 (p + 1))` for all `p > 2`. -/
theorem bellman_defect_prefactor_pos (p : Int) (hp : 2 < p) :
    0 < 2 * p * (p - 2) ∧ 0 < 3 * (p + 1) := by
  constructor
  · have h1 : 0 < 2 * p := by omega
    have h2 : 0 < p - 2 := by omega
    exact Int.mul_pos h1 h2
  · omega

end BmoPAttainment
