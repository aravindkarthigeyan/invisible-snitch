import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FunProp
open MeasureTheory Set Filter
open scoped Real Interval

namespace Snitch
noncomputable section

def g (v x : ℝ) := 1 - v * Real.sin x * Real.cos x

def alignment (v x : ℝ) :=
  ∫ u in (0 : ℝ)..x, v * (Real.sin u)^2 / g v u

lemma g_pos {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (x : ℝ) : 0 < g v x := by
  have h : Real.sin x * Real.cos x ≤ 1/2 := by
    nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]
  unfold g
  nlinarith [mul_le_mul_of_nonneg_left h hv]

lemma alignment_floor {v x : ℝ} (hv : 0 ≤ v) (hv' : v < 1)
    (h0 : 0 ≤ x) (hx : x ≤ π/2) :
    v / 2 * (Real.sin x * (1 - Real.cos x)) ≤ alignment v x := by
  let D (u : ℝ) := v / 2 * (Real.cos u * (1 - Real.cos u) + Real.sin u * Real.sin u)
  have hI : IntervalIntegrable D volume 0 x := by
    apply Continuous.intervalIntegrable
    unfold D
    fun_prop
  have hF : ∀ u ∈ Set.uIcc 0 x,
      HasDerivAt (fun y => v/2 * (Real.sin y * (1 - Real.cos y))) (D u) u := by
    intro u _
    convert ((Real.hasDerivAt_sin u).mul ((Real.hasDerivAt_cos u).const_sub 1)).const_mul (v/2) using 1
    simp [D]
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hI
  simp only [Real.sin_zero, zero_mul, mul_zero, sub_zero] at hL
  rw [← hL]
  unfold alignment
  apply intervalIntegral.integral_mono_on h0 hI
  · apply Continuous.intervalIntegrable
    have hc : Continuous (fun u => v * (Real.sin u)^2) := by fun_prop
    have hd : Continuous (g v) := by unfold g; fun_prop
    exact hc.div hd (fun u => (g_pos hv hv' u).ne')
  intro u hu
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (x := u) ⟨by linarith [hu.1, Real.pi_pos], hu.2.trans hx⟩
  have hg : g v u ≤ 1 := sub_le_self 1 (mul_nonneg (mul_nonneg hv hs) hc)
  have h : D u ≤ v * Real.sin u ^ 2 := by
    have ha : Real.cos u * (1-Real.cos u) + Real.sin u * Real.sin u ≤ 2 * Real.sin u ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq u, Real.cos_le_one u]
    unfold D
    nlinarith [mul_le_mul_of_nonneg_left ha hv]
  exact h.trans ((le_div_iff₀ (g_pos hv hv' u)).mpr
    (mul_le_of_le_one_right (by positivity) hg))

/-- This retained factor is what gives the positive cubic correction over L1. -/
theorem retained_factor {v x : ℝ} (hv : 0 ≤ v) (hv' : v < 1)
    (h0 : 0 ≤ x) (hx : x ≤ π/2) :
    1 + v * Real.sin x / 2 ≤ Real.exp (alignment v x) / Real.sqrt (g v x) := by
  have h := Real.log_le_sub_one_of_pos (g_pos hv hv' x)
  have hs : v * Real.sin x / 2 ≤ alignment v x - Real.log (g v x)/2 := by
    have ha := alignment_floor hv hv' h0 hx
    unfold g at *
    linarith
  have he := (Real.exp_le_exp.mpr hs)
  rw [Real.exp_sub, Real.exp_half (Real.log (g v x)), Real.exp_log (g_pos hv hv' x)] at he
  exact le_trans (by linarith [Real.add_one_le_exp (v * Real.sin x / 2)]) he

/-- The pointwise folded-angle rate inequality. Variables are the speed,
tangent sine, gap, tangent length, absolute sideways speed, weight, angle
derivative and drift term v sin(x) cos(x). -/
theorem folded_rate {v s r l y E dx z : ℝ} (hv : 0 ≤ v) (hr : 0 < r)
    (hl : 0 ≤ l) (hE : 0 ≤ E) (hz : z < 1) (hd : z - y ≤ r * dx) :
    v*l*s^2/r * (E/(1-z))*(1-y) ≤ E*(v*l*s^2/r + l*(v*s^2/(1-z))*dx) := by
  have hp : 0 < 1-z := sub_pos.mpr hz
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ E*v*l*s^2 by positivity)]

def windRate (v k j Z r : ℝ) :=
  2*v * (1 - (1-v)*r) * k^2 + 2*v^2*k*j^2 * (1 - (1-v)*r)^2 / Z

lemma rate_expansion {v k j Z r : ℝ} (hv : 0 ≤ v) (hZ : 0 < Z)
    (hr : 0 ≤ 1 - (1-v)*r) :
    windRate v k j Z r ≤ 2*v*(1 - (1-v)*r)*(k + v*j^2*(1 - (1-v)*r)/(2*Z))^2 := by
  let b := 1 - (1-v)*r
  have h : 0 ≤ 2*v*b*(v*j^2*b/(2*Z))^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hv) hr) (sq_nonneg _)
  unfold windRate
  unfold b at h
  apply sub_nonneg.mp
  convert h using 1
  field_simp
  ring

/-- Integration of the rate, with the geometric estimate on the derivative
and the capture budget explicit as hypotheses. No equation at contact. -/
theorem wind_budget {v k j Z : ℝ} {P : ℝ → ℝ}
    (hv : v < 1) (hZ : 0 < Z)
    (ac : AbsolutelyContinuousOnInterval P 0 (1/(1-v)))
    (hend : P (1/(1-v)) ≤ Z^2)
    (rate : ∀ᵐ r, r ∈ Ioo 0 (1/(1-v)) → windRate v k j Z r ≤ deriv P r) :
    P 0 + v*k^2/(1-v) + 2*v^2*k*j^2/(3*(1-v)*Z) ≤ Z^2 := by
  have hd : 0 < 1-v := sub_pos.mpr hv
  let t := 1/(1-v)
  have ht : 0 ≤ t := by unfold t; positivity
  let B (r : ℝ) := 1 - (1-v)*r
  let A (r : ℝ) := -(v*k^2/(1-v)) * (B r)^2 - (2*v^2*k*j^2/(3*(1-v)*Z)) * (B r)^3
  have hint : IntervalIntegrable (windRate v k j Z) volume 0 t := by
    apply Continuous.intervalIntegrable
    unfold windRate
    fun_prop
  have hi : ∀ r ∈ Set.uIcc 0 t, HasDerivAt A (windRate v k j Z r) r := by
    intro r _
    have hb : HasDerivAt B (-(1-v)) r := by
      simpa [B] using ((hasDerivAt_id' r).const_mul (1-v)).const_sub 1
    convert (((hb.pow 2).const_mul (-(v*k^2/(1-v)))).sub
      ((hb.pow 3).const_mul (2*v^2*k*j^2/(3*(1-v)*Z)))) using 1
    · norm_num [windRate, B]
      field_simp
      ring
  have haux : 0 ≤ ∫ r in (0:ℝ)..t, (deriv P r - windRate v k j Z r) := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict ht
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc 0 t)),
      ae_restrict_of_ae (volume.ae_ne t), ae_restrict_of_ae (volume.ae_ne (0:ℝ)),
      ae_restrict_of_ae rate] with r hr hr1 hr2 h
    exact sub_nonneg.mpr (h ⟨lt_of_le_of_ne hr.1 (Ne.symm hr2), lt_of_le_of_ne hr.2 hr1⟩)
  rw [intervalIntegral.integral_sub ac.intervalIntegrable_deriv hint, ac.integral_deriv_eq_sub,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hi hint] at haux
  have hBt : B t = 0 := by unfold B t; field_simp; ring
  have hB0 : B 0 = 1 := by simp [B]
  unfold A at haux
  rw [hBt,hB0] at haux
  norm_num at haux hend
  linarith

lemma positive_root_comparison {Z z A B : ℝ} (hZ : 0 < Z) (hz : 0 < z) (hB : 0 < B)
    (h : A+B/Z ≤ Z^2) (he : z^2 = A+B/z) : z ≤ Z := by
  by_contra! hf
  have ha := div_lt_div_of_pos_left hB hZ hf
  nlinarith

end
end Snitch
