import Snitch.Pursuit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Module

open Set Filter
open scoped Topology NNReal

namespace Snitch.Ray
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v a r d s t : ℝ} {e : E} {H S : ℝ → E}

/-- Extend by a constant velocity, using the same function on both sides of the join. -/
def go (H : ℝ → E) (a : ℝ) (e : E) (t : ℝ) : E :=
  H (min t a) + (t - min t a) • e

lemma go_before (h : t ≤ a) : go H a e t = H t := by simp [go, min_eq_left h]
lemma go_after (h : a ≤ t) : go H a e t = H a + (t-a) • e := by simp [go, min_eq_right h]

lemma go_lip (ha : 0 ≤ a) (he : ‖e‖ ≤ 1) (hH : LipschitzOnWith 1 H (Icc 0 a)) :
    LipschitzOnWith 1 (go H a e) (Ici 0) := by
  have hpair : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      dist (go H a e x) (go H a e y) ≤ dist x y := by
    intro x y hx hxy
    have h := hH.dist_le_mul (min y a) ⟨le_min (hx.trans hxy) ha,min_le_right _ _⟩
      (min x a) ⟨le_min hx ha,min_le_right _ _⟩
    have h₁ : min x a ≤ min y a := min_le_min hxy le_rfl
    have h₂ : 0 ≤ y - min y a - (x - min x a) := by
      rcases le_total y a with hya|hay
      · rw [min_eq_left hya, min_eq_left (hxy.trans hya)]
        linarith
      · rw [min_eq_right hay]
        rcases le_total x a with hxa|hax
        · rw [min_eq_left hxa]; linarith
        · rw [min_eq_right hax]; linarith
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h₁)] at h
    rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy),
      go, go, add_sub_add_comm, ← sub_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h₂]
    linarith [mul_le_of_le_one_right h₂ he]
  apply LipschitzOnWith.mk_one
  intro x hx y hy
  rcases le_total x y with h|h
  · exact hpair x y hx h
  · rw [dist_comm, dist_comm x y]; exact hpair y x hy h

lemma go_right_deriv (h : a ≤ t) : HasDerivWithinAt (go H a e) e (Ici a) t := by
  have hd := (((hasDerivAt_id' t).sub_const a).smul_const e).const_add (H a)
  rw [one_smul] at hd
  exact hd.hasDerivWithinAt.congr (fun _ hr => go_after hr) (go_after h)

lemma ray_unit (hr : 0 < r) (he : ‖e‖ = 1) : bearing (r • e) = e := by
  rw [bearing, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one, inv_smul_smul₀ hr.ne']

/-- A preparation coming from the equal-speed system. -/
structure Aligned (H S : ℝ → E) (a : ℝ) (e : E) (r : ℝ) : Prop where
  duration : 0 < a
  unit : ‖e‖ = 1
  radius : 0 < r
  lip : LipschitzOnWith 1 H (Icc 0 a)
  apart : ∀ t ∈ Icc 0 a, S t ≠ H t
  law : ∀ t ∈ Icc 0 a, HasDerivWithinAt S (bearing (S t - H t)) (Icc 0 a) t
  ray : S a - H a = r • e

def slow (v : ℝ) (H : ℝ → E) (x : ℝ) := H (v*x)
def pursuer (v : ℝ) (H : ℝ → E) (a : ℝ) (e : E) := go (slow v H) (a/v) e
def target (v : ℝ) (S : ℝ → E) (a : ℝ) (e : E) := go (slow v S) (a/v) (v • e)
def time (v a r : ℝ) := a/v + r/(1-v)

lemma slow_map (hv : 0 < v) : MapsTo (fun x => v*x) (Icc 0 (a/v)) (Icc 0 a) := by
  intro x hx
  exact ⟨mul_nonneg hv.le hx.1, (mul_comm v x).le.trans ((le_div_iff₀ hv).mp hx.2)⟩

lemma pursuer_lip (hv : 0 < v) (hv' : v < 1) (h : Aligned H S a e r) :
    LipschitzOnWith 1 (pursuer v H a e) (Ici 0) := by
  apply go_lip (div_nonneg h.duration.le hv.le) h.unit.le
  apply LipschitzOnWith.mk_one
  intro x hx y hy
  have hg := h.lip.dist_le_mul _ (slow_map hv hx) _ (slow_map hv hy)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hv] at hg
  exact hg.trans (by rw [Real.dist_eq]; exact mul_le_of_le_one_left (abs_nonneg _) hv'.le)

lemma slow_law (hv : 0 < v) (h : Aligned H S a e r) (ht : t ∈ Icc 0 (a/v)) :
    HasDerivWithinAt (target v S a e)
      (v • bearing (slow v S t - slow v H t)) (Icc 0 (a/v)) t := by
  have hd := (hasDerivAt_id' t).const_mul v
  rw [mul_one] at hd
  exact ((h.law _ (slow_map hv ht)).scomp t hd.hasDerivWithinAt (slow_map hv)).congr
    (fun _ hs => go_before hs.2) (go_before ht.2)

lemma after_diff (hv : 0 < v) (h : Aligned H S a e r) (ht : a/v ≤ t) :
    target v S a e t - pursuer v H a e t = (r - (1-v)*(t-a/v)) • e := by
  rw [target, pursuer, go_after ht, go_after ht, slow, slow, mul_div_cancel₀ _ hv.ne',
    add_sub_add_comm, h.ray]
  module

lemma target_differentiable (hv : 0 < v) (h : Aligned H S a e r) :
    DifferentiableOn ℝ (target v S a e) (Ici 0) := by
  intro x hx
  have ha := div_pos h.duration hv
  rcases lt_trichotomy x (a/v) with hx'|hx'|hx'
  · exact (slow_law hv h ⟨hx,hx'.le⟩).differentiableWithinAt.mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx')))
  · subst x
    have hl := slow_law hv h ⟨ha.le,le_rfl⟩
    rw [slow, slow, mul_div_cancel₀ _ hv.ne', h.ray, ray_unit h.radius h.unit] at hl
    have hd := hl.union (go_right_deriv (H := slow v S) (a := a/v) (e := v • e) le_rfl)
    rw [Icc_union_Ici_eq_Ici ha.le] at hd
    exact hd.differentiableWithinAt
  · exact ((go_right_deriv (H := slow v S) (e := v • e) hx'.le).hasDerivAt
      (Ici_mem_nhds hx')).differentiableAt.differentiableWithinAt

lemma gap_positive (hv' : v < 1) (ht : t < time v a r) :
    0 < r - (1-v)*(t-a/v) := by
  have h : t-a/v < r/(1-v) := by unfold time at ht; linarith
  linarith [(lt_div_iff₀ (sub_pos.mpr hv')).mp h]

/-- One path, independent of the label and its radius, exactly catches
every target satisfying the common alignment condition. -/
theorem hit (hv : 0 < v) (hv' : v < 1) (h : Aligned H S a e r) :
    Hit v (pursuer v H a e) (target v S a e) (time v a r) := by
  have ha := div_pos h.duration hv
  have hr := div_pos h.radius (sub_pos.mpr hv')
  have hj : a/v ≤ time v a r := le_add_of_nonneg_right hr.le
  refine ⟨ha.trans_le hj, (target_differentiable hv h).continuousOn.mono
    (fun _ hx => hx.1), ?_, ?_, ?_⟩
  · intro x hx
    rcases le_total x (a/v) with hpre|hpost
    · rw [target, pursuer, go_before hpre, go_before hpre]
      exact h.apart _ (slow_map hv ⟨hx.1,hpre⟩)
    · apply sub_ne_zero.mp
      rw [after_diff hv h hpost]
      apply smul_ne_zero (gap_positive hv' hx.2).ne'
      exact norm_ne_zero_iff.mp (by rw [h.unit]; norm_num)
  · intro x hx
    rcases lt_trichotomy x (a/v) with hx'|hx'|hx'
    · rw [target, pursuer, go_before hx'.le, go_before hx'.le]
      exact (slow_law hv h ⟨hx.1.le,hx'.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx')
    · subst x
      have hl := slow_law hv h ⟨ha.le,le_rfl⟩
      rw [slow, slow, mul_div_cancel₀ _ hv.ne', h.ray, ray_unit h.radius h.unit] at hl
      have hd := hl.union (go_right_deriv (H := slow v S) (a := a/v) (e := v • e) le_rfl)
      rw [Icc_union_Ici_eq_Ici ha.le] at hd
      rw [after_diff hv h le_rfl, ray_unit (gap_positive hv' hx.2) h.unit]
      exact hd.hasDerivAt (Ici_mem_nhds ha)
    · rw [after_diff hv h hx'.le, ray_unit (gap_positive hv' hx.2) h.unit]
      exact (go_right_deriv hx'.le).hasDerivAt (Ici_mem_nhds hx')
  · apply sub_eq_zero.mp
    rw [after_diff hv h hj, time, add_sub_cancel_left,
      mul_div_cancel₀ _ (sub_pos.mpr hv').ne', sub_self, zero_smul]

theorem initial (hv : 0 < v) (h : Aligned H S a e r) :
    pursuer v H a e 0 = H 0 ∧ target v S a e 0 = S 0 := by
  have ha := (div_pos h.duration hv).le
  simp [pursuer, target, go_before ha, slow]

theorem deadline (hv : (1:ℝ)/2 ≤ v) (hv' : v < 1) (h : Aligned H S a e r)
    (hr : r ≤ d + 2*a) : time v a r ≤ (d+3*a)/(1-v) := by
  have hv0 : 0 < v := by linarith
  have ha := h.duration
  have hq := div_le_div_of_nonneg_left ha.le (sub_pos.mpr hv') (show 1-v ≤ v by linarith)
  unfold time
  refine (add_le_add_left hq _ |>.trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hv').le

end
end Snitch.Ray
