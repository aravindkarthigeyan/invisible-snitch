import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory
open scoped Interval NNReal

/-!
The path may wait, turn, or change speed. The differential equation is
assumed only on the open interval before contact. The plane is a special
case of the finite-dimensional real Hilbert space used here.
-/
namespace Snitch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v a b s t : ℝ} {H S Q : ℝ → E}

noncomputable def bearing (x : E) := ‖x‖⁻¹ • x

structure Hit (v : ℝ) (H S : ℝ → E) (t : ℝ) : Prop where
  positive : 0 < t
  cont : ContinuousOn S (Icc 0 t)
  apart : ∀ r ∈ Ico 0 t, S r ≠ H r
  law : ∀ r ∈ Ioo 0 t, HasDerivAt S (v • bearing (S r - H r)) r
  meet : S t = H t

lemma bearing_norm (x : E) (hx : x ≠ 0) : ‖bearing x‖ = 1 := by
  rw [bearing, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

lemma bearing_inner (x : E) : ⟪x, bearing x⟫ = ‖x‖ := by
  by_cases h : x = 0
  · simp [h]
  rw [bearing, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hn := norm_ne_zero_iff.mpr h
  field_simp

lemma bearing_mono {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 ≤ ⟪x-y, bearing x - bearing y⟫ := by
  have h₁ := real_inner_le_norm x (bearing y)
  have h₂ := real_inner_le_norm y (bearing x)
  rw [bearing_norm y hy, mul_one] at h₁
  rw [bearing_norm x hx, mul_one] at h₂
  rw [inner_sub_left, inner_sub_right, inner_sub_right, bearing_inner, bearing_inner]
  linarith

/-- Distances cannot decrease, including in the limit at the earlier hit. -/
theorem noncontraction (hv : 0 ≤ v) (hp : Hit v H S a) (hq : Hit v H Q b)
    (hab : a ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ a) :
    ‖S s - Q s‖ ≤ ‖S t - Q t‖ := by
  have hcont : ContinuousOn (fun r => ‖S r - Q r‖ ^ 2) (Icc 0 a) :=
    (hp.cont.sub (hq.cont.mono (Icc_subset_Icc_right hab))).norm.pow 2
  have hd : ∀ r ∈ interior (Icc 0 a), 0 ≤ deriv (fun z => ‖S z - Q z‖ ^ 2) r ∧
      DifferentiableAt ℝ (fun z => ‖S z - Q z‖ ^ 2) r := by
    rw [interior_Icc]
    intro r hr
    have hr' : r ∈ Ioo 0 b := ⟨hr.1, hr.2.trans_le hab⟩
    have hd := ((hp.law r hr).sub (hq.law r hr')).norm_sq
    simp only [Pi.sub_apply] at hd
    refine ⟨?_, hd.differentiableAt⟩
    rw [hd.deriv, ← smul_sub, real_inner_smul_right]
    have h := bearing_mono (sub_ne_zero.mpr (hp.apart r ⟨hr.1.le,hr.2⟩))
      (sub_ne_zero.mpr (hq.apart r ⟨hr'.1.le,hr'.2⟩))
    rw [sub_sub_sub_cancel_right] at h
    exact mul_nonneg (by norm_num) (mul_nonneg hv h)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hcont
    (fun r hr => (hd r hr).2.differentiableWithinAt) (fun r hr => (hd r hr).1)
  have h : ‖S s - Q s‖ ^ 2 ≤ ‖S t - Q t‖ ^ 2 :=
    hm ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma Hit.lip (hp : Hit v H S t) (hv : 0 ≤ v) :
    LipschitzOnWith ⟨v,hv⟩ S (Icc 0 t) := by
  have h : LipschitzOnWith ⟨v,hv⟩ S (Ioo 0 t) := by
    refine (convex_Ioo 0 t).lipschitzOnWith_of_nnNorm_deriv_le
      (fun r hr => (hp.law r hr).differentiableAt) ?_
    intro r hr
    change ‖deriv S r‖ ≤ v
    rw [(hp.law r hr).deriv, norm_smul, Real.norm_of_nonneg hv,
      bearing_norm _ (sub_ne_zero.mpr (hp.apart r ⟨hr.1.le,hr.2⟩)), mul_one]
  rw [← closure_Ioo hp.positive.ne]
  exact h.closure (by rw [closure_Ioo hp.positive.ne]; exact hp.cont)

lemma range_deriv (hp : Hit v H S t) (hr : s ∈ Ioo 0 t) (hH : DifferentiableAt ℝ H s) :
    HasDerivAt (fun r => ‖S r - H r‖) (v - ⟪deriv H s, bearing (S s - H s)⟫) s := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.apart s ⟨hr.1.le,hr.2⟩))
  have h := ((hp.law s hr).sub hH.hasDerivAt).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Pi.sub_apply, Real.sqrt_sq (norm_nonneg _)] at h
  rw [inner_sub_right, real_inner_smul_right, bearing_inner, real_inner_comm (deriv H s) (S s - H s)] at h
  convert h using 1
  rw [bearing, real_inner_smul_right]
  field_simp

variable [FiniteDimensional ℝ E]

/-- Exact accounting from an arbitrary time through contact. -/
theorem accounting (hv : 0 ≤ v) (hp : Hit v H S t)
    (hH : LipschitzOnWith 1 H (Icc 0 t)) (hs : 0 ≤ s) (hst : s ≤ t) :
    (1-v)*(t-s) = ‖S s-H s‖ +
      ∫ r in s..t, (1 - ⟪deriv H r, bearing (S r - H r)⟫) := by
  let R (r : ℝ) := ‖S r - H r‖
  have hac : AbsolutelyContinuousOnInterval R s t := by
    have h := lipschitzWith_one_norm.comp_lipschitzOnWith ((hp.lip hv).sub hH)
    exact (h.mono (by rw [uIcc_of_le hst]; exact Icc_subset_Icc_left hs)).absolutelyContinuousOnInterval
  have heq : (∫ r in s..t, (1 - ⟪deriv H r, bearing (S r - H r)⟫)) =
      ∫ r in s..t, ((1-v) + deriv R r) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hH.ae_differentiableWithinAt_of_mem_real, Measure.ae_ne (volume : Measure ℝ) t]
      with r hdiff hne hr
    rw [uIoc_of_le hst] at hr
    have hr' : r ∈ Ioo 0 t := ⟨hs.trans_lt hr.1, lt_of_le_of_ne hr.2 hne⟩
    have hdr := (hdiff ⟨hr'.1.le,hr.2⟩).differentiableAt (Icc_mem_nhds hr'.1 hr'.2)
    have hrange : deriv R r = v - ⟪deriv H r, bearing (S r-H r)⟫ :=
      (range_deriv hp hr' hdr).deriv
    rw [hrange]
    ring
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const hac.intervalIntegrable_deriv,
    intervalIntegral.integral_const, hac.integral_deriv_eq_sub, smul_eq_mul]
  simp only [R, hp.meet, sub_self, norm_zero]
  ring

theorem closing (hv : 0 ≤ v) (hp : Hit v H S t)
    (hH : LipschitzOnWith 1 H (Icc 0 t)) (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖S s - H s‖ ≤ (1-v)*(t-s) := by
  rw [accounting hv hp hH hs hst]
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg_of_ae_restrict hst
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc s t)),
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) t), ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 0)]
    with r hr ht hzero
  have hr' : r ∈ Ioo 0 t := ⟨lt_of_le_of_ne (hs.trans hr.1) (Ne.symm hzero),
    lt_of_le_of_ne hr.2 ht⟩
  have h := real_inner_le_norm (deriv H r) (bearing (S r - H r))
  rw [bearing_norm _ (sub_ne_zero.mpr (hp.apart r ⟨hr'.1.le,hr'.2⟩)), mul_one] at h
  exact sub_nonneg.mpr (h.trans (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr'.1 hr'.2) hH))

theorem separation (hv : 0 ≤ v) (hp : Hit v H S a) (hq : Hit v H Q b)
    (hH : LipschitzOnWith 1 H (Icc 0 b)) (hab : a ≤ b) (hs : 0 ≤ s) (hsa : s ≤ a) :
    ‖S s-Q s‖ ≤ (1-v)*(b-a) := by
  have h := noncontraction hv hp hq hab hs hsa le_rfl
  rw [hp.meet, norm_sub_rev (H a) (Q a)] at h
  exact h.trans (closing hv hq hH hp.positive.le hab)

end Snitch
