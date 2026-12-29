import Snitch.Coupled
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace Interval NNReal
noncomputable section
namespace Snitch.Transfer
variable {v a b s t l : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H S Q : ℝ → E}

lemma slope (hv : 0 ≤ v) (hv' : v ≤ 1) (hp : Hit v H S a)
    (hq : Hit v H Q b) (ht : t ∈ Ioo 0 a) (ht' : t ∈ Ioo 0 b)
    (hd : DifferentiableAt ℝ H t) (hu : ‖deriv H t‖ ≤ 1) (hdist : 0 < ‖Q t - S t‖) :
    0 ≤ deriv (orderedCost v H S Q) t := by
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


lemma continuous_cost (hv : 0 ≤ v) (hv' : v ≤ 1) (hp : Hit v H S a)
    (hq : Hit v H Q b) (hH : LipschitzOnWith 1 H (Icc 0 l))
    (hla : l ≤ a) (hlb : l ≤ b) (hs : 0 ≤ s) (hsa : s ≤ l) (hdist : ∀ r ∈ Icc s l, 0 < ‖Q r - S r‖) :
    AbsolutelyContinuousOnInterval (orderedCost v H S Q) s l := by
  have ha : uIcc s l ⊆ Icc 0 l := by rw [uIcc_of_le hsa]; exact Icc_subset_Icc_left hs
  have hb : uIcc s l ⊆ Icc 0 b := ha.trans (Icc_subset_Icc_right hlb)
  have hX := (hq.lip hv).mono hb
  have hY := (hp.lip hv).mono (ha.trans (Icc_subset_Icc_right hla))
  have hU := hH.mono ha
  have hD : AbsolutelyContinuousOnInterval (fun r => ‖Q r - S r‖) s l :=
    (lipschitzWith_one_norm.comp_lipschitzOnWith (hX.sub hY)).absolutelyContinuousOnInterval
  have hn : AbsolutelyContinuousOnInterval (fun r => ‖Q r - H r‖ - ‖S r - H r‖) s l :=
    (lipschitzWith_one_norm.comp_lipschitzOnWith (hX.sub hU)).absolutelyContinuousOnInterval.sub
      (lipschitzWith_one_norm.comp_lipschitzOnWith (hY.sub hU)).absolutelyContinuousOnInterval
  rw [← uIcc_of_le hsa] at hdist
  have hratio : AbsolutelyContinuousOnInterval
      (fun r => chordQ ‖Q r - H r‖ ‖S r - H r‖ ‖Q r - S r‖) s l := by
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

/-- No hypothesis on the order of actual hits. -/
theorem mono (hv : 0 ≤ v) (hv' : v ≤ 1) (hp : Hit v H S a) (hq : Hit v H Q b)
    (hH : LipschitzOnWith 1 H (Icc 0 l))
    (hla : l ≤ a) (hlb : l ≤ b) (hs : 0 ≤ s) (hsl : s ≤ l) :
    orderedCost v H S Q s ≤ orderedCost v H S Q l := by
  by_cases hzero : Q s = S s
  · have hvv : 0 ≤ orderedCost v H S Q l :=
      mul_nonneg (norm_nonneg _) (chordWeight_pos _ _).le
    simpa [orderedCost,hzero] using hvv
  have hdist : ∀ r ∈ Icc s l, 0 < ‖Q r-S r‖ := by
    intro r hr
    rcases le_total a b with hab|hba
    · rw [norm_sub_rev]
      exact (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzero))).trans_le
        (noncontraction hv hp hq hab hs hr.1 (hr.2.trans hla))
    · exact (norm_pos_iff.mpr (sub_ne_zero.mpr hzero)).trans_le
        (noncontraction hv hq hp hba hs hr.1 (hr.2.trans hlb))
  have hac := continuous_cost hv hv' hp hq hH hla hlb hs hsl hdist
  have hg : 0 ≤ ∫ r in s..l, deriv (orderedCost v H S Q) r := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hsl
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc s l)),
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) l),
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 0),
      ae_restrict_of_ae hH.ae_differentiableWithinAt_of_mem_real] with r hr hrl hrz hd
    have hr' : r ∈ Ioo 0 l := ⟨lt_of_le_of_ne (hs.trans hr.1) (Ne.symm hrz),
      lt_of_le_of_ne hr.2 hrl⟩
    have hnb := Icc_mem_nhds hr'.1 hr'.2
    exact slope hv hv' hp hq ⟨hr'.1,hr'.2.trans_le hla⟩ ⟨hr'.1,hr'.2.trans_le hlb⟩
      ((hd ⟨hr'.1.le,hr.2⟩).differentiableAt hnb)
      (norm_deriv_le_of_lipschitzOn hnb hH) (hdist r hr)
  rw [hac.integral_deriv_eq_sub, sub_nonneg] at hg
  exact hg

variable {A J x q : ℝ}

lemma ratio_min (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : 0 ≤ A) (hx : x ∈ Icc (0:ℝ) 1) (hj : J = A*(v*chordS x))
    :
    lineRatio v A J (-x) ≤ (A+J*|q|)/chordWeight v q := by
  have hx' := hx.1
  have hn : 0 ≤ J := by rw [hj]; unfold chordS; positivity
  rcases le_total q 0 with h|h
  · rw [abs_of_nonpos h, mul_neg, ← sub_eq_add_neg]
    change _ ≤ lineRatio v A J q
    rcases le_total q (-x) with h₁|h₁
    · apply lineRatio_anti (a := q) (b := -x) hv hv' _ ⟨le_rfl,h₁⟩ ⟨h₁,le_rfl⟩ h₁
      intro t ht
      rw [hj]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (chordS_le (by nlinarith [ht.2])) hv) ha
    · apply lineRatio_mono (a := -x) (b := q) hv hv' _ ⟨le_rfl,h₁⟩ ⟨h₁,le_rfl⟩ h₁
      intro t ht
      rw [hj]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (chordS_le (by nlinarith [ht.1,ht.2])) hv) ha
  have h₀ : lineRatio v A J (-x) ≤ lineRatio v A J 0 := by
    apply lineRatio_mono (a := -x) (b := 0) hv hv' _
      ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
    intro t ht
    rw [hj]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (chordS_le (by nlinarith [ht.1,ht.2])) hv) ha
  have h₁ : lineRatio v A 0 0 ≤ lineRatio v A 0 q :=
    lineRatio_mono (a := 0) (b := q) hv hv'
      (fun t _ => by unfold chordS; positivity) ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  simp only [lineRatio,mul_zero,zero_mul,sub_zero] at h₀ h₁
  exact (h₀.trans h₁).trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hn (abs_nonneg q))) (chordWeight_pos _ _).le)


/-- The earlier orientation survives in a later unoriented length and
radial-variation budget, even if it reverses both radial and hit order. -/
theorem carry (hv : 0 ≤ v) (hv' : v ≤ 1) (hp : Hit v H S a) (hq : Hit v H Q b)
    (hH : LipschitzOnWith 1 H (Icc 0 l))
    (hla : l ≤ a) (hlb : l ≤ b) (hs : 0 ≤ s) (hsl : s ≤ l)
    (ha : 0 < A) (hx : x ∈ Icc (0:ℝ) 1) (hj : J = A*(v*chordS x)) :
    lineRatio v A J (-x) * orderedCost v H S Q s ≤
      A * ‖Q l - S l‖ + J * |‖Q l-H l‖ - ‖S l-H l‖| := by
  have hJ : 0 ≤ J := by rw [hj]; unfold chordS; positivity
  have hr : 0 ≤ lineRatio v A J (-x) := by
    rw [lineRatio,mul_neg,sub_neg_eq_add]
    exact div_nonneg (by have hx₀ := hx.1; positivity) (chordWeight_pos _ _).le
  apply le_trans (mul_le_mul_of_nonneg_left (mono hv hv' hp hq hH hla hlb hs hsl) hr)
  unfold orderedCost
  generalize hD : ‖Q l - S l‖ = D
  generalize hM : ‖Q l-H l‖ = M
  generalize hN : ‖S l-H l‖ = N
  have hd : 0 ≤ D := hD ▸ norm_nonneg _
  rcases hd.eq_or_lt with h|h
  · rw [← h]; simp; positivity
  have h1 := (le_div_iff₀ (chordWeight_pos v (chordQ M N D))).mp
    (ratio_min (q := chordQ M N D) hv hv' ha.le hx hj)
  rw [chordQ, abs_div, abs_of_pos h] at h1
  rw [chordQ]
  apply le_trans (b := (A+J*(|M-N|/D))*D)
  · linarith [mul_le_mul_of_nonneg_right h1 h.le]
  · exact le_of_eq (by field_simp)

end Snitch.Transfer
