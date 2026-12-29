import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Round 28. The difference of adjacent averages is a single, higher order
average of the derivative. The two endpoint masses are included. -/
noncomputable section
open MeasureTheory Set
open scoped Nat Interval
namespace Snitch.Beta

def raw (l r : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, (t^l*(1-t)^r)*g t

def avg : ℕ → ℕ → (ℝ → ℝ) → ℝ
  | 0, _, g => g 0
  | _+1, 0, g => g 1
  | l+1, r+1, g => ((l+r+1)! : ℝ) / ((l ! : ℝ) * r !) * raw l r g

variable {g g' : ℝ → ℝ}

lemma raw_step (l r : ℕ) (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' t) t) :
    raw l r g' = (1:ℝ)^l*(1-1)^r*g 1 - (0:ℝ)^l*(1-0)^r*g 0 -
      ((l:ℝ)*raw (l-1) r g - (r:ℝ)*raw l (r-1) g) := by
  let f := fun t : ℝ => t^l * (1-t)^r
  let F := fun t : ℝ => (l:ℝ)*t^(l-1)*(1-t)^r - (r:ℝ)*t^l*(1-t)^(r-1)
  have hf : Continuous f := by unfold f; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have df : ∀ t, HasDerivAt f (F t) t := by
    intro t
    unfold f F
    convert ((hasDerivAt_id' t).fun_pow l).fun_mul
      (((hasDerivAt_id' t).const_sub 1).fun_pow r) using 1
    ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) hf.continuousOn hg.continuousOn
    (fun t _ => df t) (by simpa using hd : ∀ t ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1),
       HasDerivAt g (g' t) t)
    (hF.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)
  unfold raw
  rw [show (fun t : ℝ => t^l*(1-t)^r*g' t) = fun t => f t*g' t from rfl,h]
  unfold f
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  apply intervalIntegral.integral_congr
  intro t _
  unfold F
  ring

/-- Equality (28.2), with p = l + r and j = l. -/
theorem difference (l r : ℕ) (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' t) t) :
    avg (l+1) r g - avg l (r+1) g =
      avg (l+1) (r+1) g' / ((l:ℝ)+r+1) := by
  have h := raw_step l r hg hg' hd
  cases l <;> cases r <;>
    simp only [avg,h, Nat.succ_sub_one,zero_pow (Nat.succ_ne_zero _), one_pow,
      sub_self,sub_zero,pow_zero, Nat.factorial_zero, Nat.cast_zero, Nat.cast_one,
      Nat.zero_add, Nat.add_zero, Nat.cast_succ, zero_mul,one_mul,mul_one,
      Nat.add_succ, Nat.succ_add] <;>
    simp only [Nat.succ_eq_add_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one] <;>
    field_simp <;> ring


lemma constant (l r : ℕ) (c : ℝ) : avg l r (fun _ => c) = c := by
  induction l generalizing r with
  | zero => rfl
  | succ l ih =>
    have h := difference l r (continuous_const (y := c)) (continuous_const (y := (0:ℝ)))
      (fun t _ => hasDerivAt_const t c)
    rw [ih] at h
    have hz : avg (l+1) (r+1) (fun _ => 0) = 0 := by simp [avg, raw]
    rw [hz, zero_div] at h
    exact sub_eq_zero.mp h

lemma mono {f : ℝ → ℝ} (l r : ℕ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ g t) : avg l r f ≤ avg l r g := by
  cases l with
  | zero => exact h 0 (left_mem_Icc.mpr zero_le_one)
  | succ l =>
    cases r with
    | zero => exact h 1 (right_mem_Icc.mpr zero_le_one)
    | succ r =>
      simp only [avg, raw]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply intervalIntegral.integral_mono_on zero_le_one
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro t ht
      exact mul_le_mul_of_nonneg_left (h t ht)
        (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _))

lemma bound (l r : ℕ) (hg : Continuous g) {m : ℝ}
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ m) : |avg l r g| ≤ m := by
  rw [abs_le]
  constructor
  · have h := mono l r (continuous_const (y := -m)) hg
      (fun t ht => (abs_le.mp (hb t ht)).1)
    rwa [constant] at h
  · have h := mono l r hg (continuous_const (y := m))
      (fun t ht => (abs_le.mp (hb t ht)).2)
    rwa [constant] at h

theorem adjacent_bound (l r : ℕ) (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' t) t)
    {m : ℝ} (hb : ∀ t ∈ Icc (0:ℝ) 1, |g' t| ≤ m) :
    |avg (l+1) r g - avg l (r+1) g| ≤ m/((l:ℝ)+r+1) := by
  rw [difference l r hg hg' hd, abs_div, abs_of_pos (by positivity : (0:ℝ) < l+r+1)]
  exact div_le_div_of_nonneg_right (bound _ _ hg' hb) (by positivity)

end Snitch.Beta
