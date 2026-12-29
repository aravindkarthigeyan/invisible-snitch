import Snitch.Ordered
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.GCongr
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace Interval
noncomputable section
namespace Snitch.Departure

variable {a b c d p m : ℝ} {f g : ℝ → ℝ}

/-- A continuous injective arc in a line covers a neighborhood of an
interior value if its two endpoints are both far from that value. -/
theorem covers (hc : a < c) (hc' : c < b)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (h₁ : d ≤ |f a-f c|) (h₂ : d ≤ |f b-f c|) (hp : |p-f c| ≤ d) :
    p ∈ f '' Icc a b := by
  have hab := (hc.trans hc').le
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hc₀ : c ∈ Icc a b := ⟨hc.le,hc'.le⟩
  obtain ⟨hp₁,hp₂⟩ := abs_sub_le_iff.mp hp
  rcases hf.strictMonoOn_of_injOn_Icc' hab hi with h|h
  · rw [abs_of_neg (sub_neg.mpr (h ha hc₀ hc))] at h₁
    rw [abs_of_pos (sub_pos.mpr (h hc₀ hb hc'))] at h₂
    exact intermediate_value_Icc hab hf ⟨by linarith,by linarith⟩
  · rw [abs_of_pos (sub_pos.mpr (h ha hc₀ hc))] at h₁
    rw [abs_of_neg (sub_neg.mpr (h hc₀ hb hc'))] at h₂
    exact intermediate_value_Icc' hab hf ⟨by linarith,by linarith⟩

theorem no_line {r s t : ℝ} (hc : a < c) (hc' : c < b) (hs : r < s) (hs' : s < t)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hg : ContinuousOn g (Icc r t)) (hj : InjOn g (Icc r t))
    (h₁ : d ≤ |f a-f c|) (h₂ : d ≤ |f b-f c|)
    (h₃ : d ≤ |g r-g s|) (h₄ : d ≤ |g t-g s|)
    (hp : |f c-g s| ≤ 2*d) :
    ¬Disjoint (f '' Icc a b) (g '' Icc r t) := by
  obtain ⟨hp₁,hp₂⟩ := abs_sub_le_iff.mp hp
  intro hd
  have hfa := covers (p := (f c+g s)/2) hc hc' hf hi h₁ h₂
    (abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩)
  have hga := covers (p := (f c+g s)/2) hs hs' hg hj h₃ h₄
    (abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩)
  exact disjoint_left.mp hd hfa hga

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X Y : ℝ → E} {x y : E} {v u : ℝ}

lemma chord_upper (_hv : 0 ≤ v) (hv' : v ≤ 1) (hm : 0 < m)
    (hx : m ≤ ‖x‖) (hy : m ≤ ‖y‖) :
    m * (2 * ⟪x-y, v • (bearing x-bearing y)⟫) ≤ 2 * ‖x-y‖^2 := by
  have h₁ := norm_pos_iff.mp (hm.trans_le hx)
  have h₂ := norm_pos_iff.mp (hm.trans_le hy)
  have h₃ := chord_norm h₁ h₂
  have hb : m * (‖x‖+‖y‖) ≤ 2*(‖x‖ * ‖y‖) := by
    nlinarith [mul_le_mul_of_nonneg_right hx (norm_nonneg y),
      mul_le_mul_of_nonneg_right hy (norm_nonneg x)]
  rw [real_inner_smul_right,show 2*(v*⟪x-y,bearing x-bearing y⟫) =
    v*(2*⟪x-y,bearing x-bearing y⟫) by ring, chord_inner h₁ h₂]
  calc
    _ ≤ m * (1*((‖x‖+‖y‖)*‖bearing x - bearing y‖^2)) := by gcongr
    _ = (m*(‖x‖+‖y‖))*‖bearing x - bearing y‖^2 := by ring
    _ ≤ 2*(‖x‖*‖y‖)*‖bearing x - bearing y‖^2 := by gcongr
    _ ≤ _ := by linarith [sq_nonneg (‖x‖-‖y‖)]

/-- Raising the squared chord to an integer power avoids any restriction
that the two positions be distinct. Time here is age since departure. -/
theorem power_bound {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (ha : 0 < a) (hab : a ≤ b) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hm : 0 < m) (hjk : 2*(j:ℝ) ≤ k*m)
    (hC : ContinuousOn (X-Y) (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt (X-Y) (v • (bearing (X t)-bearing (Y t))) t)
    (hR : ∀ t ∈ Ioo a b, m*t ≤ ‖X t‖ ∧ m*t ≤ ‖Y t‖) :
    (‖X b-Y b‖^2)^j * a^k ≤ (‖X a-Y a‖^2)^j * b^k := by
  let D := fun t => ‖X t-Y t‖^2
  let F := fun t => (D t)^j / t^k
  have cb : 0 < b := ha.trans_le hab
  have hc : ContinuousOn D (Icc a b) := hC.norm.pow 2
  have cf : ContinuousOn F (Icc a b) := (hc.pow j).div
    (continuousOn_id.pow k) (fun t ht => pow_ne_zero k (ha.trans_le ht.1).ne')
  have hdF : ∀ t ∈ interior (Icc a b), DifferentiableAt ℝ F t ∧ deriv F t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    have ht' := ha.trans ht.1
    let z := 2*⟪X t-Y t,v • (bearing (X t)-bearing (Y t))⟫
    have dh : HasDerivAt D z t := (h t ht).norm_sq
    have df := (dh.pow j).div ((hasDerivAt_id' t).pow k) (pow_ne_zero k ht'.ne')
    refine ⟨df.differentiableAt, ?_⟩
    rw [show deriv F t = _ from df.deriv]
    simp only [Pi.pow_apply, mul_one]
    have hd : 0 ≤ D t := sq_nonneg _
    have h₀ : m*t*z ≤ 2*D t := chord_upper hv hv' (by positivity)
      (hR t ht).1 (hR t ht).2
    have h₁ : (j:ℝ)*t*z ≤ k*D t := by
      apply (mul_le_mul_iff_right₀ hm).mp
      linarith [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) j),
        mul_le_mul_of_nonneg_right hjk hd]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply sub_nonpos.mpr
    have hp := mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ D t^(j-1)*t^(k-1) by positivity)
    convert hp using 1
    · rw [show t^k = t^(k-1)*t by rw [← pow_succ, Nat.sub_add_cancel hk] ]
      ring
    · rw [show D t^j = D t^(j-1)*D t by rw [← pow_succ,Nat.sub_add_cancel hj] ]
      ring
  have hA := antitoneOn_of_deriv_nonpos (convex_Icc a b) cf
    (fun t ht => (hdF t ht).1.differentiableWithinAt) (fun t ht => (hdF t ht).2)
  exact (div_le_div_iff₀ (pow_pos cb k) (pow_pos ha k)).mp
    (hA (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)


/-- Fast emergence at unit target speed is unique, without a derivative of
Harry at the release time. -/
theorem unique_fast (hb : 0 < b)
    (hC : ContinuousOn (X-Y) (Ioc 0 b))
    (h : ∀ t ∈ Ioo 0 b, HasDerivAt (X-Y) (bearing (X t)-bearing (Y t)) t)
    (hR : ∀ t ∈ Ioo 0 b, (1.5:ℝ)*t ≤ ‖X t‖ ∧ (1.5:ℝ)*t ≤ ‖Y t‖)
    (h0 : ∀ t ∈ Ioo 0 b, ‖X t-Y t‖ ≤ 4*t) : X b = Y b := by
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), (‖X b-Y b‖^2)^3 ≤ (4:ℝ)^6*a^2*b^4 := by
    filter_upwards [Ioo_mem_nhdsGT hb] with a ha
    have hab := ha.2.le
    have hC' : ContinuousOn (X-Y) (Icc a b) :=
      hC.mono (fun _ h' => ⟨ha.1.trans_le h'.1,h'.2⟩)
    have hp := power_bound (j := 3) (k := 4) (v := 1) (m := 1.5)
      (by norm_num) (by norm_num) ha.1 hab (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hC'
      (fun t ht => by rw [one_smul]; exact h t ⟨ha.1.trans ht.1,ht.2⟩)
      (fun t ht => hR t ⟨ha.1.trans ht.1,ht.2⟩)
    apply (mul_le_mul_iff_left₀ (pow_pos ha.1 4)).mp
    refine hp.trans ?_
    calc
      _ ≤ ((4*a)^2)^3*b^4 := by gcongr; exact h0 a ha
      _ = _ := by ring
  have ht : Tendsto (fun a : ℝ => (4:ℝ)^6*a^2*b^4) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => (4:ℝ)^6*a^2*b^4) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (hc.tendsto 0)
  have hz : (‖X b-Y b‖^2)^3 ≤ 0 := ge_of_tendsto ht he
  have hx : (‖X b-Y b‖^2)^3 = 0 := le_antisymm hz (by positivity)
  exact sub_eq_zero.mp (by simpa using hx)


/-- The integer-power version of the quantitative exponent 5/9
for a range increasing at least as fast as 1.8 times age. -/
theorem exponent_five_ninths (ha : 0 < a) (hab : a ≤ b)
    (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hC : ContinuousOn (X-Y) (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt (X-Y) (v • (bearing (X t)-bearing (Y t))) t)
    (hR : ∀ t ∈ Ioo a b, 1.8*t ≤ ‖X t‖ ∧ 1.8*t ≤ ‖Y t‖) :
    ‖X b-Y b‖^18*a^10 ≤ ‖X a-Y a‖^18*b^10 := by
  have hp := power_bound (j := 9) (k := 10) (by norm_num) (by norm_num)
    ha hab hv hv' (by norm_num : (0:ℝ) < 1.8) (by norm_num) hC h hR
  simpa only [← pow_mul, Nat.reduceMul] using hp

end Snitch.Departure
