import Snitch.Pursuit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace Interval NNReal

noncomputable section
namespace Snitch

/-- Signed radial order on a chord, with the later hit first in the arguments. -/
def chordQ (A B D : ℝ) : ℝ := (A - B) / D
def chordS (q : ℝ) := Real.sqrt (1 - q ^ 2)
def chordRate (v q : ℝ) := v * chordS q / (1 - v * q * chordS q)
def chordWeight (v x : ℝ) := Real.exp (∫ q in x..1, chordRate v q)
def halfInv (A B : ℝ) := (A + B) / (2 * (A * B))

variable {v x q A B D : ℝ}

lemma chordDen (hv : 0 ≤ v) (hv' : v ≤ 1) (q : ℝ) : 0 < 1 - v * q * chordS q := by
  by_cases h : 0 ≤ 1 - q^2
  · have hsq : chordS q ^ 2 = 1 - q^2 := Real.sq_sqrt h
    have hq : q * chordS q ≤ 1 / 2 := by nlinarith [sq_nonneg (q - chordS q)]
    nlinarith [mul_le_mul_of_nonneg_left hq hv]
  · simp [chordS, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]

lemma continuous_chordRate (hv : 0 ≤ v) (hv' : v ≤ 1) : Continuous (chordRate v) := by
  have hs : Continuous chordS := by unfold chordS; fun_prop
  exact (continuous_const.mul hs).div
    (continuous_const.sub ((continuous_const.mul continuous_id').mul hs))
    fun q => (chordDen hv hv' q).ne'

lemma chordWeight_deriv (hv : 0 ≤ v) (hv' : v ≤ 1) (x : ℝ) :
    HasDerivAt (chordWeight v) (chordWeight v x * -chordRate v x) x := by
  have h := continuous_chordRate hv hv'
  exact (intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable x 1)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).exp

lemma chordWeight_smooth (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ContDiff ℝ 1 (chordWeight v) := by
  have hd : Differentiable ℝ (chordWeight v) :=
    fun x => (chordWeight_deriv hv hv' x).differentiableAt
  refine contDiff_one_iff_deriv.mpr ⟨hd, ?_⟩
  have he : deriv (chordWeight v) = fun x => chordWeight v x * -chordRate v x :=
    funext fun x => (chordWeight_deriv hv hv' x).deriv
  rw [he]
  exact hd.continuous.mul (continuous_chordRate hv hv').neg

lemma chordWeight_pos (v x : ℝ) : 0 < chordWeight v x := Real.exp_pos _

@[simp] lemma chordWeight_one (v : ℝ) : chordWeight v 1 = 1 := by simp [chordWeight]

lemma chordS_sq (h : |q| ≤ 1) : chordS q ^ 2 = 1 - q ^ 2 := by
  apply Real.sq_sqrt
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  nlinarith

lemma chordQ_le (hD : 0 < D) (h : |A-B| ≤ D) : |chordQ A B D| ≤ 1 := by
  rw [chordQ, abs_div, abs_of_pos hD, div_le_iff₀ hD, one_mul]
  exact h

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X Y : E}

lemma chord_norm (hX : X ≠ 0) (hY : Y ≠ 0) :
    ‖X - Y‖ ^ 2 - (‖X‖ - ‖Y‖) ^ 2 =
    ‖X‖ * ‖Y‖ * ‖bearing X - bearing Y‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, bearing_norm _ hX, bearing_norm _ hY,
    bearing, bearing, real_inner_smul_left, real_inner_smul_right]
  have h₁ := norm_ne_zero_iff.mpr hX
  have h₂ := norm_ne_zero_iff.mpr hY
  field_simp
  ring

lemma chord_inner (hX : X ≠ 0) (hY : Y ≠ 0) :
    2 * ⟪X - Y, bearing X - bearing Y⟫ =
    (‖X‖ + ‖Y‖) * ‖bearing X - bearing Y‖ ^ 2 := by
  rw [norm_sub_sq_real, bearing_norm _ hX, bearing_norm _ hY,
    inner_sub_left, inner_sub_right, inner_sub_right, bearing_inner, bearing_inner,
    bearing, bearing, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm X Y]
  have h₁ := norm_ne_zero_iff.mpr hX
  have h₂ := norm_ne_zero_iff.mpr hY
  field_simp
  ring

end Geometry

variable {M N : ℝ}

lemma chord_factor (hD : 0 < D) (hAB : |A-B| ≤ D)
    (he : D^2 - (A-B)^2 = A*B*M^2) :
    D^2 * chordS (chordQ A B D) ^ 2 = A*B*M^2 := by
  rw [chordS_sq (chordQ_le hD hAB), ← he, chordQ]
  field_simp

lemma chord_amgm (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (he : D^2 * chordS q ^ 2 = A*B*M^2) :
    M ≤ D * halfInv A B * chordS q := by
  have hs : 0 ≤ chordS q := Real.sqrt_nonneg _
  have hL : 0 ≤ halfInv A B := by unfold halfInv; positivity
  apply le_of_sq_le_sq _ (by positivity)
  calc
    M ^ 2 ≤ M^2 * ((A+B)^2 / (4*(A*B))) := by
      apply le_mul_of_one_le_right (sq_nonneg _)
      rw [le_div_iff₀ (by positivity : 0 < 4*(A*B))]
      nlinarith [sq_nonneg (A-B)]
    _ = (D * halfInv A B * chordS q)^2 := by
      calc
        _ = A*B*M^2 * halfInv A B ^ 2 := by unfold halfInv; field_simp; ring
        _ = _ := by rw [← he]; ring

lemma chord_slope (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (he : D^2 * chordS q ^ 2 = A*B*M^2) (hn : 2 * N = (A+B)*M^2) (v : ℝ) :
    2 * (v * N) / (2 * D) = D * (v * halfInv A B * chordS q ^ 2) := by
  calc
    _ = v * (A+B)*M^2 / (2 * D) := by rw [show 2*(v*N) = v * (2*N) by ring, hn]; ring
    _ = v * halfInv A B * (A*B*M^2) / D := by unfold halfInv; field_simp
    _ = _ := by rw [← he]; field_simp


/-- The absolute continuity step will use this scalar estimate at each
differentiability point. The numerator derivative is bounded by hN. -/
lemma product_slope {L P : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (hD : 0 < D)
    (hq : q = (A-B)/D) (hN : N ≤ D*L*chordS q)
    (hP : P = D * (v * L * chordS q ^ 2)) :
    0 ≤ P * chordWeight v q + D * (chordWeight v q * -chordRate v q *
      ((N * D - (A-B)*P) / D^2)) := by
  have he : A-B = q * D := by rw [hq]; field_simp
  have hs : 0 ≤ chordS q := Real.sqrt_nonneg _
  have hf := chordWeight_pos v q
  have hg := chordDen hv hv' q
  rw [hP, he, chordRate]
  calc
    0 ≤ chordWeight v q * (v * chordS q) * (D * L * chordS q - N)
        / (1 - v * q * chordS q) :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hN)) hg.le
    _ = _ := by
      generalize hge : 1-v*q*chordS q = g at hg ⊢
      field_simp
      rw [← hge]
      ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b s t : ℝ} {H S Q : ℝ → E}

def orderedCost (v : ℝ) (H S Q : ℝ → E) (t : ℝ) :=
  ‖Q t - S t‖ * chordWeight v (chordQ ‖Q t - H t‖ ‖S t - H t‖ ‖Q t - S t‖)

lemma orderedCost_slope (hv : 0 ≤ v) (hv' : v ≤ 1) (hp : Hit v H S a)
    (hq : Hit v H Q b) (hab : a ≤ b) (ht : t ∈ Ioo 0 a)
    (hd : DifferentiableAt ℝ H t) (hu : ‖deriv H t‖ ≤ 1) (hdist : 0 < ‖Q t - S t‖) :
    0 ≤ deriv (orderedCost v H S Q) t := by
  have ht' : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans_le hab⟩
  have hX := sub_ne_zero.mpr (hq.apart t ⟨ht'.1.le,ht'.2⟩)
  have hY := sub_ne_zero.mpr (hp.apart t ⟨ht.1.le,ht.2⟩)
  have hA := norm_pos_iff.mpr hX
  have hB := norm_pos_iff.mpr hY
  have habs := abs_norm_sub_norm_le (Q t - H t) (S t - H t)
  have hlen := chord_norm hX hY
  have hinner := chord_inner hX hY
  rw [sub_sub_sub_cancel_right] at habs hlen hinner
  have he := chord_factor hdist habs hlen
  have ham := chord_amgm hA hB hdist he
  have hslope := chord_slope hA hB hdist he hinner v
  have hn := (range_deriv hq ht' hd).sub (range_deriv hp ht hd)
  have hD := ((hq.law t ht').sub (hp.law t ht)).norm_sq.sqrt (pow_ne_zero 2 hdist.ne')
  simp only [Pi.sub_apply, Real.sqrt_sq (norm_nonneg _), ← smul_sub,
    real_inner_smul_right] at hD
  have hratio := hn.div hD hdist.ne'
  have hprod := hD.mul ((chordWeight_deriv hv hv' _).comp t hratio)
  rw [show deriv (orderedCost v H S Q) t = _ from hprod.deriv]
  simp only [Pi.div_apply, Pi.sub_apply, Function.comp_apply]
  apply product_slope hv hv' hdist rfl _ hslope
  have hin := abs_real_inner_le_norm (deriv H t)
    (bearing (Q t-H t) - bearing (S t-H t))
  have hub := mul_le_of_le_one_left (norm_nonneg
    (bearing (Q t-H t) - bearing (S t-H t))) hu
  have hn' := (abs_le.mp (hin.trans (hub.trans ham))).1
  rw [inner_sub_right] at hn'
  change _ ≤ _ * _ * chordS (chordQ _ _ _)
  linarith


lemma ac_inv_pos {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g s t)
    (h : ∀ x ∈ uIcc s t, 0 < g x) :
    AbsolutelyContinuousOnInterval (fun x => (g x)⁻¹) s t := by
  obtain ⟨l,hl,hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hg.continuousOn
  obtain ⟨r,_,hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hg.continuousOn
  have hpos : ∀ x ∈ Icc (g l) (g r), x ≠ 0 :=
    fun x hx => ((h _ hl).trans_le hx.1).ne'
  have hi : ContDiffOn ℝ 1 (fun x : ℝ => x⁻¹) (Icc (g l) (g r)) :=
    contDiffOn_id.inv hpos
  obtain ⟨_, hL⟩ := hi.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact hL.comp_absolutelyContinuousOnInterval
    (fun _ hx => ⟨hmin hx,hmax hx⟩) hg

lemma orderedCost_ac (hv : 0 ≤ v) (hv' : v ≤ 1) (hp : Hit v H S a)
    (hq : Hit v H Q b) (hH : LipschitzOnWith 1 H (Icc 0 b))
    (hab : a ≤ b) (hs : 0 ≤ s) (hsa : s ≤ a) (hdist : ∀ r ∈ Icc s a, 0 < ‖Q r - S r‖) :
    AbsolutelyContinuousOnInterval (orderedCost v H S Q) s a := by
  have ha : uIcc s a ⊆ Icc 0 a := by rw [uIcc_of_le hsa]; exact Icc_subset_Icc_left hs
  have hb : uIcc s a ⊆ Icc 0 b := ha.trans (Icc_subset_Icc_right hab)
  have hX := (hq.lip hv).mono hb
  have hY := (hp.lip hv).mono ha
  have hU := hH.mono hb
  have hD : AbsolutelyContinuousOnInterval (fun r => ‖Q r - S r‖) s a :=
    (lipschitzWith_one_norm.comp_lipschitzOnWith (hX.sub hY)).absolutelyContinuousOnInterval
  have hn : AbsolutelyContinuousOnInterval (fun r => ‖Q r - H r‖ - ‖S r - H r‖) s a :=
    (lipschitzWith_one_norm.comp_lipschitzOnWith (hX.sub hU)).absolutelyContinuousOnInterval.sub
      (lipschitzWith_one_norm.comp_lipschitzOnWith (hY.sub hU)).absolutelyContinuousOnInterval
  rw [← uIcc_of_le hsa] at hdist
  have hratio : AbsolutelyContinuousOnInterval
      (fun r => chordQ ‖Q r - H r‖ ‖S r - H r‖ ‖Q r - S r‖) s a := by
    simp only [chordQ, div_eq_mul_inv]
    exact hn.mul (ac_inv_pos hD hdist)
  obtain ⟨_, hL⟩ := (chordWeight_smooth hv hv').contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-1) 1) isCompact_Icc
  refine hD.mul (hL.comp_absolutelyContinuousOnInterval ?_ hratio)
  intro r hr
  have h := abs_norm_sub_norm_le (Q r - H r) (S r - H r)
  rw [sub_sub_sub_cancel_right] at h
  exact abs_le.mp (chordQ_le (hdist r hr) h)

variable [FiniteDimensional ℝ E]

/-- The ordered two-point cost bounds the separation of the hit times.
No differentiability assumption on Harry at an individual time is needed. -/
theorem ordered_separation (hv : 0 ≤ v) (hv' : v ≤ 1) (hp : Hit v H S a)
    (hq : Hit v H Q b) (hH : LipschitzOnWith 1 H (Icc 0 b))
    (hab : a ≤ b) (hs : 0 ≤ s) (hsa : s ≤ a) :
    orderedCost v H S Q s ≤ (1-v)*(b-a) := by
  by_cases hzero : Q s = S s
  · have h := separation hv hp hq hH hab hs hsa
    simpa [orderedCost, hzero] using h
  have hdist : ∀ r ∈ Icc s a, 0 < ‖Q r - S r‖ := by
    intro r hr
    rw [norm_sub_rev]
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzero))).trans_le
      (noncontraction hv hp hq hab hs hr.1 hr.2)
  have hac := orderedCost_ac hv hv' hp hq hH hab hs hsa hdist
  have hg : 0 ≤ ∫ r in s..a, deriv (orderedCost v H S Q) r := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hsa
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc s a)),
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) a),
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 0),
      ae_restrict_of_ae hH.ae_differentiableWithinAt_of_mem_real] with r hr hra hrz hd
    have hr' : r ∈ Ioo 0 a := ⟨lt_of_le_of_ne (hs.trans hr.1) (Ne.symm hrz),
      lt_of_le_of_ne hr.2 hra⟩
    have hnb := Icc_mem_nhds hr'.1 (hr'.2.trans_le hab)
    exact orderedCost_slope hv hv' hp hq hab hr'
      ((hd ⟨hr'.1.le,hr.2.trans hab⟩).differentiableAt hnb)
      (norm_deriv_le_of_lipschitzOn hnb hH) (hdist r hr)
  rw [hac.integral_deriv_eq_sub, sub_nonneg] at hg
  refine hg.trans ?_
  have hd := hdist a ⟨hsa,le_rfl⟩
  rw [hp.meet] at hd
  rw [orderedCost, hp.meet, sub_self, norm_zero, chordQ, sub_zero, div_self hd.ne',
    chordWeight_one, mul_one]
  exact closing hv hq hH hp.positive.le hab

end Snitch
