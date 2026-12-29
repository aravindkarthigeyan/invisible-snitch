import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Nat
open Finset
noncomputable section
namespace Snitch

def transform (p : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  iteratedDeriv p (fun z : ℝ => z^(p-1) * f z) x / (p ! : ℝ)

/-- The initial-data transform at the zero anchor, on every monomial. -/
theorem transform_monomial {p : ℕ} (hp : 1 ≤ p) (m : ℕ) (x : ℝ) :
    transform p (fun z => z^m) x =
      ((p+m-1).choose p : ℝ) * x^(m-1) := by
  have hfac : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  unfold transform
  simp only [← pow_add]
  rw [iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose,
    show p-1+m = p+m-1 by omega, show p+m-1-p = m-1 by omega, Nat.cast_mul]
  field_simp

/-- A binomial estimate retaining the exponential base 27/4. -/
theorem transform_binom_bound (p : ℕ) :
    ((3*p).choose p : ℝ) ≤ ((27:ℝ)/4)^p := by
  have h : 1^p * (2:ℝ)^(3*p-p) * ↑((3*p).choose p) ≤ (1+2:ℝ)^(3*p) := by
    rw [add_pow]
    exact single_le_sum (f := fun i => (1:ℝ)^i * 2^(3*p-i) * ↑((3*p).choose i))
      (fun _ _ => by positivity) (mem_range.mpr (show p < 3*p+1 by omega))
  rw [one_pow, one_mul, show 3*p-p = 2*p by omega, pow_mul, pow_mul] at h
  norm_num at h
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem circular_cost {p : ℕ} (hp : 1 ≤ p) :
    transform p (fun z => z^(2*p)) 1 ≤ ((27:ℝ)/4)^p := by
  rw [transform_monomial hp, one_pow, mul_one]
  refine le_trans ?_ (transform_binom_bound p)
  exact_mod_cast (Nat.choose_le_choose p (show p+2*p-1 ≤ 3*p by omega))

end Snitch
