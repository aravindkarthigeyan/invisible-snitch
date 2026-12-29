import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The Cauchy kernel cancellation in (26.15) and the two parts of the
contour estimate. n below is one less than the order of the operator. -/

noncomputable section
namespace Snitch.Kernel

/-- The binomial sum in the Cauchy representation, before integration. -/
theorem resum (n : ℕ) (z u w : ℂ) (hz : z ≠ w) :
    (∑ k ∈ Finset.range (n+1), ((n+1).choose (k+1) : ℂ) * (k+1 : ℂ) *
      ((w-u)/(z-w))^k / (z-w)^2) =
      (n+1 : ℂ) / (z-w)^2 * ((z-u)/(z-w))^n := by
  have he : (z-u)/(z-w) = (w-u)/(z-w) + 1 := by
    have hu := sub_ne_zero.mpr hz
    field_simp
    ring
  rw [he,add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hn : ((n+1).choose (k+1) : ℂ) * (k+1 : ℂ) =
      (n+1 : ℂ) * (n.choose k : ℂ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  rw [hn,one_pow]
  ring

theorem left {u w : ℝ} (hu : 0 ≤ u) (hw : u ≤ w)
    {z : ℂ} (hz : z.re ≤ 0) :
    ‖(z-u)/(z-w)‖ ≤ 1 := by
  have h : ‖z-u‖ ≤ ‖z-w‖ := by
    have ha := Complex.sq_norm_sub_sq_re (z-u)
    have hb := Complex.sq_norm_sub_sq_re (z-w)
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im] at ha hb
    have hc : 0 ≤ (w-u)*(w+u-2*z.re) :=
      mul_nonneg (sub_nonneg.mpr hw) (by linarith)
    nlinarith [norm_nonneg (z-u), norm_nonneg (z-w)]
  rw [norm_div]
  exact div_le_one_of_le₀ h (norm_nonneg _)

theorem arc {u w b : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hw : u ≤ w)
    (hm : w ≤ 4*b) {z : ℂ} (hz : 100*b ≤ ‖z‖) :
    ‖(z-u)/(z-w)‖ ≤ 1+(w-u)/(96*b) := by
  have h1 : ‖(w : ℂ)‖ = w := by rw [Complex.norm_real,Real.norm_of_nonneg (hu.trans hw)]
  have h2 : ‖(w : ℂ)-u‖ = w-u := by
    rw [← Complex.ofReal_sub, Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hw)]
  have h3 := norm_sub_norm_le z (w : ℂ)
  rw [h1] at h3
  have hp : 96*b ≤ ‖z-w‖ := by linarith
  have hp' : 0 < ‖z-w‖ := by linarith
  have h4 := norm_add_le (z-(w : ℂ)) ((w : ℂ)-u)
  rw [sub_add_sub_cancel, h2] at h4
  rw [norm_div]
  calc
    _ ≤ (‖z-w‖+(w-u))/‖z-w‖ := div_le_div_of_nonneg_right h4 hp'.le
    _ = 1+(w-u)/‖z-w‖ := by rw [add_div,div_self hp'.ne']
    _ ≤ _ := by
      apply add_le_add_right
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hw) (by positivity) hp

/-- A single estimate on the full contour. -/
theorem estimate (n : ℕ) {u w b : ℝ} (hb : 0 < b) (hu : 0 ≤ u)
    (hw : u ≤ w) (hm : w ≤ 4*b) {z : ℂ} (hz : z.re ≤ 0 ∨ 100*b ≤ ‖z‖) :
    ‖((z-u)/(z-w))^n‖ ≤ Real.exp (((n : ℝ)+1)/(20*b)*(w-u)/2) := by
  have h : ‖(z-u)/(z-w)‖ ≤ 1+(w-u)/(96*b) := by
    rcases hz with hz|hz
    · exact (left hu hw hz).trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hw)
        (by positivity)))
    · exact arc hb hu hw hm hz
  have he : 1+(w-u)/(96*b) ≤ Real.exp ((w-u)/(96*b)) := by
    linarith [Real.add_one_le_exp ((w-u)/(96*b))]
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.trans he) n).trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hw)]

/-- In the reference equation the cancellation in the slope derivative
is exact even before taking large p. -/
theorem slope {M h w p B y' w' : ℝ} (hw : 0 < w)
    (hy : y' = (p-1)*(1-B)*M-p*h) (hx : w' = -1-(p-1)*B) :
    (y'*w-(w*M)*w')/w^2 = p*(M-h)/w := by
  rw [hy,hx]
  field_simp
  ring

/-- Algebraic normalization of the new parabolic coordinate. -/
theorem reverse_chart {w r y : ℝ} (hr : 0 < r) (hw : 0 < w)
    (he : r^2 = w^2+y^2) :
    (r-w)/2 = y^2/(2*(r+w)) := by
  field_simp
  nlinarith

end Snitch.Kernel
