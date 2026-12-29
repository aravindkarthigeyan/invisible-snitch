import Snitch.Pursuit
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
open Set Filter MeasureTheory
open scoped Topology Interval NNReal
noncomputable section
namespace Snitch.Chase

variable {a s t g b : ℝ}

lemma near_integral (h : 0 < g) :
    (∫ x in (0:ℝ)..s, x ^ (g-1)) = s ^ g / g := by
  rw [integral_rpow (Or.inl (by linarith : -1 < g-1)),
    sub_add_cancel, Real.zero_rpow h.ne', sub_zero]

lemma far_integral (hg : 0 < g) (ha : 0 ≤ a) (hs : a < s) :
    (∫ t in (0:ℝ)..a, (s-t) ^ (-1-g)) ≤ (s-a) ^ (-g) / g := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-1-g)) s, sub_zero]
  have h : 0 ∉ [[s-a,s]] := by
    rw [uIcc_of_le (sub_le_self s ha)]
    exact fun h => (sub_pos.mpr hs).not_ge h.1
  rw [integral_rpow (Or.inr ⟨(by linarith : -1-g ≠ -1),h⟩),
    show -1-g+1 = -g by ring, div_neg_eq_neg_div, ← neg_div]
  apply div_le_div_of_nonneg_right _ hg.le
  have hsp : 0 ≤ s := ha.trans hs.le
  linarith [Real.rpow_nonneg hsp (-g)]

/-- This is the gain that avoids a logarithm in the spatial Hölder estimate. -/
lemma weighted_far {h α σ : ℝ} (hh : 0 < h) (hσ : 0 < σ) (hs : a < s)
    (ha : 0 ≤ a) (hsmall : h ≤ s-a) :
    h^α * (∫ t in (0:ℝ)..a, (s-t) ^ (-1-σ)) ≤
      h^α * ((2:ℝ)^σ * (s+h-a) ^ (-σ) / σ) := by
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hh.le _)
  apply (far_integral hσ ha hs).trans
  apply div_le_div_of_nonneg_right _ hσ.le
  have hsa := sub_pos.mpr hs
  have hsha : 0 < s+h-a := by linarith
  have hr := Real.rpow_le_rpow_of_nonpos hsha
    (show s+h-a ≤ 2*(s-a) by linarith) (neg_nonpos.mpr hσ.le)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hsa.le,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hr
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^σ)).mp hr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H R V : ℝ → E} {τ G : ℝ → ℝ} {v B : ℝ}

/-- An inverse of the physical clock on a sweep segment. -/
structure InverseClock (τ G : ℝ → ℝ) (B : ℝ) : Prop where
  extent : 0 < B
  zero : G 0 = 0
  final : G (τ B) = B
  increasing : StrictMonoOn G (Icc 0 (τ B))
  duration : 0 < τ B
  cont : ContinuousOn G (Icc 0 (τ B))
  right : ∀ t ∈ Icc 0 (τ B), τ (G t) = t

lemma InverseClock.maps (h : InverseClock τ G B) : MapsTo G (Icc 0 (τ B)) (Icc 0 B) := by
  intro t ht
  have h₁ := h.increasing.monotoneOn (left_mem_Icc.mpr h.duration.le) ht ht.1
  have h₂ := h.increasing.monotoneOn ht (right_mem_Icc.mpr h.duration.le) ht.2
  rw [h.zero] at h₁
  rw [h.final] at h₂
  exact ⟨h₁,h₂⟩

lemma InverseClock.maps_open (h : InverseClock τ G B) (ht : t ∈ Ioo 0 (τ B)) :
    G t ∈ Ioo 0 B := by
  have h₁ := h.increasing (left_mem_Icc.mpr h.duration.le) (Ioo_subset_Icc_self ht) ht.1
  have h₂ := h.increasing (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr h.duration.le) ht.2
  rw [h.zero] at h₁
  rw [h.final] at h₂
  exact ⟨h₁,h₂⟩

def rate (v : ℝ) (V : ℝ → E) (t : ℝ) := (1/(1-v)) * ‖V t‖

structure Data (v : ℝ) (V H R : ℝ → E) (τ : ℝ → ℝ) (B : ℝ) : Prop where
  slower : v < 1
  hc : ContinuousOn H (Icc 0 B)
  rc : ContinuousOn R (Icc 0 B)
  sep : ∀ a ∈ Ico 0 B, R a ≠ 0
  meet : R B = 0
  regular : ∀ a ∈ Ioo 0 B, V a ≠ 0
  clock : ∀ a ∈ Ioo 0 B, HasDerivAt τ (rate v V a) a
  path : ∀ a ∈ Ioo 0 B, HasDerivAt H ((1/(1-v)) • V a) a
  relative : ∀ a ∈ Ioo 0 B, HasDerivAt R
    (- V a + (v/(1-v) * ‖V a‖) • (bearing (R a) - bearing (V a))) a

lemma Data.rate_pos (h : Data v V H R τ B) (ha : a ∈ Ioo 0 B) :
    0 < rate v V a := mul_pos (div_pos zero_lt_one (sub_pos.mpr h.slower))
      (norm_pos_iff.mpr (h.regular _ ha))

lemma Data.physical (h : Data v V H R τ B) (hi : InverseClock τ G B)
    (ht : t ∈ Ioo 0 (τ B)) : HasDerivAt G (rate v V (G t))⁻¹ t := by
  have hn := Icc_mem_nhds ht.1 ht.2
  have hm := hi.maps_open ht
  exact HasDerivAt.of_local_left_inverse
    (hi.cont.continuousAt hn) (h.clock _ hm) (h.rate_pos hm).ne'
    (by filter_upwards [hn] with x hx; exact hi.right x hx)

lemma Data.unit_speed (h : Data v V H R τ B) (hi : InverseClock τ G B)
    (ht : t ∈ Ioo 0 (τ B)) :
    HasDerivAt (H ∘ G) (bearing (V (G t))) t := by
  have hm := hi.maps_open ht
  convert (h.path _ hm).scomp t (h.physical hi ht) using 1
  rw [bearing, smul_smul]
  have hp := sub_pos.mpr h.slower
  have hv := norm_pos_iff.mpr (h.regular _ hm)
  congr 1
  unfold rate
  field_simp

lemma Data.motion (h : Data v V H R τ B) (ha : a ∈ Ioo 0 B) :
    HasDerivAt (H+R) ((rate v V a * v) • bearing (R a)) a := by
  convert (h.path _ ha).add (h.relative _ ha) using 1
  have hp := sub_pos.mpr h.slower
  have hv := norm_pos_iff.mpr (h.regular _ ha)
  rw [show bearing (V a) = ‖V a‖⁻¹ • V a from rfl, smul_sub, smul_smul]
  unfold rate
  rw [show v/(1-v) * ‖V a‖ * ‖V a‖⁻¹ = v/(1-v) by field_simp,
      show 1/(1-v)*‖V a‖ * v = v/(1-v)*‖V a‖ by ring,
      show 1/(1-v) = 1+v/(1-v) by field_simp; ring]
  module

theorem exact_hit (h : Data v V H R τ B) (hi : InverseClock τ G B) :
    Hit v (H ∘ G) ((H+R) ∘ G) (τ B) := by
  refine ⟨hi.duration, (h.hc.add h.rc).comp hi.cont hi.maps, ?_, ?_, ?_⟩
  · intro t ht
    have hlt := hi.increasing (Ico_subset_Icc_self ht)
      (right_mem_Icc.mpr hi.duration.le) ht.2
    rw [hi.final] at hlt
    have hn := h.sep (G t) ⟨(hi.maps (Ico_subset_Icc_self ht)).1,hlt⟩
    simp [hn]
  · intro t ht
    have hm := hi.maps_open ht
    have hd := (h.motion hm).scomp t (h.physical hi ht)
    rw [smul_smul,inv_mul_cancel_left₀ (h.rate_pos hm).ne'] at hd
    simpa only [Function.comp_apply, Pi.add_apply, add_sub_cancel_left] using hd
  · simp [hi.final,h.meet]

theorem clock_exists (h : Data v V H R τ B) (hb : 0 < B) (hc : ContinuousOn τ (Icc 0 B))
    (hz : τ 0 = 0) : ∃ G, InverseClock τ G B := by
  have hm : StrictMonoOn τ (Icc 0 B) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_
    rw [interior_Icc]
    intro a ha
    rw [(h.clock _ ha).deriv]
    exact h.rate_pos ha
  have h0 := left_mem_Icc.mpr hb.le
  have h1 := right_mem_Icc.mpr hb.le
  have ht := hm h0 h1 hb
  rw [hz] at ht
  have him := hc.image_Icc_of_monotoneOn hb.le hm.monotoneOn
  rw [hz] at him
  let f : Icc 0 B → Icc 0 (τ B) :=
    fun x => ⟨τ x, him ▸ mem_image_of_mem τ x.property⟩
  have hmono : StrictMono f := fun x y hxy => hm x.property y.property hxy
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,he⟩ := (show y.val ∈ τ '' Icc 0 B by rw [him]; exact y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let e := StrictMono.orderIsoOfSurjective f hmono hsur
  let G := Function.invFunOn τ (Icc 0 B)
  have hleft : LeftInvOn G τ (Icc 0 B) := hm.injOn.leftInvOn_invFunOn
  have hright : ∀ t ∈ Icc 0 (τ B), τ (G t) = t := by
    intro y hy
    rw [← him] at hy
    exact Function.invFunOn_eq hy
  have hmem : MapsTo G (Icc 0 (τ B)) (Icc 0 B) := by
    intro y hy
    rw [← him] at hy
    exact Function.invFunOn_mem hy
  refine ⟨G,hb,?_,hleft h1,?_,ht,?_,hright⟩
  · simpa [hz] using hleft h0
  · intro x hx y hy hxy
    exact (hm.lt_iff_lt (hmem hx) (hmem hy)).mp (by rw [hright _ hx,hright _ hy]; exact hxy)
  · rw [continuousOn_iff_continuous_domRestrict]
    have he : (Icc 0 (τ B)).domRestrict G = fun x => (e.symm x : ℝ) := by
      funext y
      apply hm.injOn (hmem y.property) (e.symm y).property
      rw [hright _ y.property]
      exact congrArg Subtype.val (e.apply_symm_apply y).symm
    rw [he]
    exact continuous_subtypeVal.comp e.symm.continuous

theorem admissible (h : Data v V H R τ B) (hi : InverseClock τ G B) :
    LipschitzOnWith 1 (H ∘ G) (Icc 0 (τ B)) := by
  have hl : LipschitzOnWith 1 (H ∘ G) (Ioo 0 (τ B)) := by
    refine (convex_Ioo _ _).lipschitzOnWith_of_nnNorm_deriv_le
      (fun t ht => (h.unit_speed hi ht).differentiableAt) ?_
    intro t ht
    change ‖deriv (H ∘ G) t‖ ≤ (1:ℝ)
    rw [(h.unit_speed hi ht).deriv,bearing_norm _ (h.regular _ (hi.maps_open ht))]
  rw [← closure_Ioo hi.duration.ne]
  exact hl.closure (by rw [closure_Ioo hi.duration.ne]; exact h.hc.comp hi.cont hi.maps)

end Snitch.Chase
