import Snitch.Crossings
import Snitch.Turn

/-! Rounds 25 and 27. A limiting chronological graph with the two prices and
the three-point inequality charges all downward levels. No interval
assumption on the set of available times. -/

open MeasureTheory Set
open Snitch.Crossings
noncomputable section

namespace Snitch.Charge

/-- Pointwise inputs on the limiting closed set. The synthetic
observation (0,0) is included. -/
structure Prices (x : ℝ → ℝ) (S : Set ℝ) (A rate h g c : ℝ) : Prop where
  pa : 0 ≤ A
  pr : 0 < rate
  base : 0 ∈ S
  zero : x 0 = 0
  pos : ∀ i ∈ S, 0 ≤ x i
  close : ∀ i ∈ S, x i ≤ i
  rise : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j - x i ≤ j-i
  dual : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j ≤ x i →
    g*(x i-x j)-c*(i-x i) ≤ j-i
  turn : ∀ k ∈ S, ∀ i ∈ S, ∀ j ∈ S, k < i → i ≤ j → x k ≤ x j → x j ≤ x i →
    x i-x k + h*(x i-x j) ≤ j-k

  step : ∀ {i j k z L L' M m Y Z : ℝ},
    L ≤ M → L ≤ L'+(M-m) → Y+A*L' ≤ k → M-Y ≤ i-k →
    M-Y+h*(M-m) ≤ j-k → j ≤ z → Z-m ≤ z-j →
    g*(M-m)-c*(i-M) ≤ j-i → Z+A*L ≤ z ∧ rate*L ≤ z

variable {S : Set ℝ} {x : ℝ → ℝ} {A rate h g c : ℝ}

lemma finite_step (p : Prices x S A rate h g c) (J : Finset ℝ)
    (hJ : (J : Set ℝ) ⊆ S) (h : (0:ℝ) ∈ J)
    (z : ℝ) (hz : z ∈ J) (he : ∀ t ∈ J, t ≤ z) :
    x z+A*volume.real (D x J) ≤ z ∧ rate*volume.real (D x J) ≤ z := by
  classical
  induction J using Finset.strongInductionOn generalizing z with
  | _ J ih =>
    obtain ⟨i,hi,hM⟩ := J.exists_max_image x ⟨0,h⟩
    have hxs := fun a (ha : a ∈ J) => p.pos a (hJ ha)
    have hD : D x J ⊆ Icc 0 (x i) := by
      rintro y ⟨s,hs,t,ht,_,h₁,h₂⟩
      exact ⟨(hxs _ ht).trans h₁.le,h₂.le.trans (hM s hs)⟩
    have hfin : volume (Icc 0 (x i)) ≠ ⊤ := by simp [Real.volume_Icc]
    have hL := measureReal_mono hD hfin
    rw [Real.volume_real_Icc,sub_zero,max_eq_left (hxs _ hi)] at hL
    have hIp := p.close i (hJ hi)
    rcases (hxs _ hi).eq_or_lt with hzero | hip
    · have hzp := p.close z (hJ hz)
      have hzp' := hxs _ hz
      constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos p.pa (show volume.real (D x J) ≤ 0 by linarith),mul_nonpos_of_nonneg_of_nonpos p.pr.le (show volume.real (D x J) ≤ 0 by linarith)]
    have hi0 : 0 < i := hip.trans_le hIp
    let T := J.filter (fun t => i ≤ t)
    obtain ⟨j,hj,hm⟩ := T.exists_min_image x ⟨i,Finset.mem_filter.mpr ⟨hi,le_rfl⟩⟩
    obtain ⟨hj',hij⟩ := Finset.mem_filter.mp hj
    let B := J.filter (fun t => t < i ∧ x t ≤ x j)
    have hb : (0:ℝ) ∈ B := Finset.mem_filter.mpr ⟨h,hi0,p.zero.le.trans (hxs _ hj')⟩
    obtain ⟨k,hk,hmax⟩ := B.exists_max_image id ⟨0,hb⟩
    obtain ⟨hk',hki,hkj⟩ := Finset.mem_filter.mp hk
    let J' := J.filter (fun t => t ≤ k)
    have hsub : J' ⊆ J := Finset.filter_subset _ _
    have hst : J' ⊂ J := (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨i,hi,fun hit => hki.not_ge (Finset.mem_filter.mp hit).2⟩
    have h₀ : (0:ℝ) ∈ J' := Finset.mem_filter.mpr
      ⟨h,(hxs _ hk').trans (p.close _ (hJ hk'))⟩
    have hkk : k ∈ J' := Finset.mem_filter.mpr ⟨hk',le_rfl⟩
    have hp := (ih J' hst (fun _ ht => hJ (hsub ht)) h₀ k hkk
      (fun _ ht => (Finset.mem_filter.mp ht).2)).1
    have hdown : D x J ⊆ D x J' ∪ Icc (x j) (x i) := by
      rintro y ⟨s,hs,t,ht,hst',h₁,h₂⟩
      rcases le_or_gt (x j) y with hh | hh
      · exact Or.inr ⟨hh,h₂.le.trans (hM _ hs)⟩
      have hlt : x t < x j := h₁.trans hh
      have hti : t < i := lt_of_not_ge (fun hle =>
        hlt.not_ge (hm t (Finset.mem_filter.mpr ⟨ht,hle⟩)))
      have htk : t ≤ k := hmax t (Finset.mem_filter.mpr ⟨ht,hti,hlt.le⟩)
      exact Or.inl ⟨s,Finset.mem_filter.mpr ⟨hs,hst'.le.trans htk⟩,
        t,Finset.mem_filter.mpr ⟨ht,htk⟩,hst',h₁,h₂⟩
    have hU : D x J' ∪ Icc (x j) (x i) ⊆ Icc 0 (x i) := by
      rintro y (⟨s,hs,t,ht,hst',h₁,h₂⟩ | hy)
      · exact hD ⟨s,hsub hs,t,hsub ht,hst',h₁,h₂⟩
      · exact ⟨(hxs j hj').trans hy.1,hy.2⟩
    have hsum := (measureReal_mono hdown (measure_ne_top_of_subset hU hfin)).trans
      (measureReal_union_le _ _)
    rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (hM _ hj'))] at hsum
    exact p.step hL hsum hp (p.rise _ (hJ hk') _ (hJ hi) hki.le)
      (p.turn _ (hJ hk') _ (hJ hi) _ (hJ hj') hki hij hkj (hM _ hj'))
      (he j hj') (p.rise _ (hJ hj') _ (hJ hz) (he _ hj'))
      (p.dual _ (hJ hi) _ (hJ hj') hij (hM _ hj'))

/-- Every compact subset of the strict downward levels admits a finite
selection of witness pairs. -/
lemma compact (p : Prices x S A rate h g c) {A : Set ℝ} (hc : IsCompact A)
    (ha : A ⊆ D x S) {b : ℝ} (ht : ∀ t ∈ S, t ≤ b) :
    rate * volume.real A ≤ b := by
  classical
  have hd : ∀ y : A, ∃ s ∈ S, ∃ t ∈ S, s < t ∧ x t < y.val ∧ y.val < x s :=
    fun y => ha y.property
  choose l hl r hr hw using hd
  let W := fun y => Ioo (x (r y)) (x (l y))
  have hW : A ⊆ ⋃ y, W y := fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,(hw ⟨y,hy⟩).2⟩
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover W (fun _ => isOpen_Ioo) hW
  let J := insert (0:ℝ) (F.image l ∪ F.image r)
  have hJ : (J : Set ℝ) ⊆ S := by
    intro t h
    simp only [J,Finset.mem_coe,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at h
    rcases h with rfl|⟨y,_,rfl⟩|⟨y,_,rfl⟩
    · exact p.base
    · exact hl y
    · exact hr y
  have hJ₀ : (0:ℝ) ∈ J := Finset.mem_insert_self _ _
  obtain ⟨z,hz,hmax⟩ := J.exists_max_image id ⟨0,hJ₀⟩
  have hh : A ⊆ D x J := by
    intro y hy
    obtain ⟨w,hf,h₁,h₂⟩ := mem_iUnion₂.mp (hF hy)
    refine ⟨l w,?_,r w,?_,(hw w).1,h₁,h₂⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
  have hsub : D x J ⊆ Icc 0 b := by
    rintro y ⟨s,hs,t,hst,_,h₁,h₂⟩
    exact ⟨(p.pos _ (hJ hst)).trans h₁.le,h₂.le.trans
      ((p.close _ (hJ hs)).trans (ht _ (hJ hs)))⟩
  have hm := measureReal_mono hh (measure_ne_top_of_subset hsub
    (show volume (Icc 0 b) ≠ ⊤ by simp [Real.volume_Icc]))
  exact (mul_le_mul_of_nonneg_left hm (p.pr.le : 0 ≤ rate)).trans
    ((finite_step p J hJ hJ₀ z hz hmax).2.trans (ht _ (hJ hz)))

/-- The limiting count, allowing arbitrary sets of observation times.
Only the preservation of double levels and the Prices hypotheses
remain external to this result. -/
theorem repeated_charge (p : Prices x S A rate h g c) {A : Set ℝ} (ha : A ⊆ Twice x S)
    {b : ℝ} (ht : ∀ t ∈ S, t ≤ b) :
    rate * volume.real A ≤ b := by
  have hr : 0 < rate := p.pr
  have hr' : 0 ≤ b/rate := div_nonneg (ht _ p.base) hr.le
  have hu : volume (U x S ∩ D x S) ≤ ENNReal.ofReal (b/rate) := by
    by_contra! h
    obtain ⟨K,hK,hc,hlt⟩ := (open_both x S).exists_lt_isCompact h
    have he := compact p hc (fun y hy => (hK hy).2) ht
    have h' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (hc.measure_lt_top (μ := volume)).ne).mpr hlt
    rw [ENNReal.toReal_ofReal hr'] at h'
    have hh := (div_lt_iff₀ hr).mp h'
    unfold Measure.real at he
    linarith
  have he := (measure_mono ha).trans ((twice_exception x S).trans hu)
  have hre := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal hr'] at hre
  rw [mul_comm]
  exact (le_div_iff₀ hr).mp hre


open Real

lemma log_bound₁ : log (172/100) < 543/1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 543/1000) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_bound₂ : log ((19/5)*(172/100)/(61336/10000)) < 64/1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 64/1000) 4)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + x/a - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  linarith

/-- The logarithmic version of the normalized contradiction (27.2). -/
theorem turn_cost {e W F : ℝ}
    (he : 0 ≤ e) (hF : 61336/10000 ≤ F) (hw : F ≤ W)
    (turn : e < 11264/10000 → W < 726/100 →
      79/100 ≤ log (1+e) + 19/5*log (W/F)) :
    726/100 ≤ W+e := by
  by_contra! h
  have h₁ := log_tangent (show 0 < 1+e by linarith) (by norm_num : (0:ℝ) < 172/100)
  have h₂ := log_tangent (show 0 < W/(61336/10000) by
    exact div_pos (by linarith) (by norm_num))
    (by norm_num : (0:ℝ) < (19/5)*(172/100)/(61336/10000))
  have h₃ : log (W/F) ≤ log (W/(61336/10000)) :=
    log_le_log (div_pos (by linarith) (by linarith))
      (div_le_div_of_nonneg_left (by linarith) (by norm_num) hF)
  linarith [turn (by linarith) (by linarith), log_bound₁, log_bound₂]

def rate27 : ℝ := 379919/44150

theorem large27 : 1721/100 < 2 * rate27 := by norm_num [rate27]

/-- External hypotheses are conditions on the limiting chronological graph.
The logarithmic turn estimate is only needed on strictly descending triples. -/
theorem bound27 {b : ℝ} {Y : Set ℝ}
    (hs : 0 ∈ S) (h₀ : x 0 = 0)
    (pos : ∀ i ∈ S, 0 ≤ x i) (close : ∀ i ∈ S, x i ≤ i)
    (rise : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j - x i ≤ j-i)
    (dual : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j ≤ x i →
      8784/1000*(x i-x j)-35/100*(i-x i) ≤ j-i)
    (turn : ∀ k ∈ S, ∀ i ∈ S, ∀ j ∈ S, 0 < k → k < i → i ≤ j → x k ≤ x j → x j < x i →
      let e := (i-k-(x i-x k))/(x i-x j)
      let W := (j-i)/(x i-x j)
      ∃ F : ℝ, 61336/10000 ≤ F ∧ F ≤ W ∧
        (e < 11264/10000 → W < 726/100 → 79/100 ≤ log (1+e)+19/5*log (W/F)))
    (ha : Y ⊆ Twice x S) (ht : ∀ t ∈ S, t ≤ b) :
    rate27 * volume.real Y ≤ b := by
  apply repeated_charge (A := 826/100) (h := 726/100)
    (g := 8784/1000) (c := 35/100) _ ha ht
  refine ⟨by norm_num,by norm_num [rate27],hs,h₀,pos,close,rise,dual,?_,?_⟩
  · intro k hk i hi j hj hki hij hkj hji
    rcases hji.eq_or_lt with he|he
    · linarith [rise _ hk _ hj (hki.le.trans hij)]
    rcases ((pos k hk).trans (close k hk)).eq_or_lt with rfl|hkp
    · linarith [close i hi,dual i hi j hj hij hji]
    have hd : 0 < x i-x j := sub_pos.mpr he
    obtain ⟨F,hf,hw,hturn⟩ := turn k hk i hi j hj hkp hki hij hkj he
    have he₀ : 0 ≤ i-k-(x i-x k) := sub_nonneg.mpr (rise k hk i hi hki.le)
    have h₁ := turn_cost (div_nonneg he₀ hd.le) hf hw hturn
    rw [← add_div,le_div_iff₀ hd] at h₁
    linarith
  · intro i j k z L L' M m Y' Z hM hL hp hr hturn hz hZ hd
    unfold rate27
    constructor <;> linarith

end Snitch.Charge
