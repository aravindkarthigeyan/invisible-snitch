import Snitch.Crossings

/-! Round 25. A limiting chronological graph with the two prices and
the three-point inequality charges all downward levels. No interval
assumption on the set of available times. -/

open MeasureTheory Set
open Snitch.Crossings
noncomputable section

namespace Snitch.Repeated

def rate : ℝ := 1662104594/204258750

lemma large : 16274/1000 < 2 * rate := by norm_num [rate]

/-- Pointwise inputs on the limiting closed set. The synthetic
observation (0,0) is included. -/
structure Prices (x : ℝ → ℝ) (S : Set ℝ) : Prop where
  base : 0 ∈ S
  zero : x 0 = 0
  pos : ∀ i ∈ S, 0 ≤ x i
  close : ∀ i ∈ S, x i ≤ i
  rise : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j - x i ≤ j-i
  dual : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j ≤ x i →
    7292/1000*(x i-x j)-85/1000*(i-x i) ≤ j-i
  turn : ∀ k ∈ S, ∀ i ∈ S, ∀ j ∈ S, k < i → i ≤ j → x k ≤ x j → x j ≤ x i →
    x i-x k + 66336/10000*(x i-x j) ≤ j-k

variable {S : Set ℝ} {x : ℝ → ℝ}

lemma one_step {i j k z L L' M m Y Z : ℝ}
    (hM : L ≤ M) (hL : L ≤ L'+(M-m))
    (hp : Y+76336/10000*L' ≤ k)
    (hr : M-Y ≤ i-k)
    (ht : M-Y+66336/10000*(M-m) ≤ j-k)
    (hz : j ≤ z) (hZ : Z-m ≤ z-j)
    (hd : 7292/1000*(M-m)-85/1000*(i-M) ≤ j-i) :
    Z+76336/10000*L ≤ z ∧ rate*L ≤ z := by
  constructor
  · linarith
  · unfold rate
    linarith

lemma finite_step (p : Prices x S) (J : Finset ℝ)
    (hJ : (J : Set ℝ) ⊆ S) (h : (0:ℝ) ∈ J)
    (z : ℝ) (hz : z ∈ J) (he : ∀ t ∈ J, t ≤ z) :
    x z+76336/10000*volume.real (D x J) ≤ z ∧ rate*volume.real (D x J) ≤ z := by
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
      unfold rate
      constructor <;> linarith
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
    exact one_step hL hsum hp (p.rise _ (hJ hk') _ (hJ hi) hki.le)
      (p.turn _ (hJ hk') _ (hJ hi) _ (hJ hj') hki hij hkj (hM _ hj'))
      (he j hj') (p.rise _ (hJ hj') _ (hJ hz) (he _ hj'))
      (p.dual _ (hJ hi) _ (hJ hj') hij (hM _ hj'))

/-- Every compact subset of the strict downward levels admits a finite
selection of witness pairs. -/
lemma compact (p : Prices x S) {A : Set ℝ} (hc : IsCompact A)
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
  exact (mul_le_mul_of_nonneg_left hm (by norm_num [rate] : 0 ≤ rate)).trans
    ((finite_step p J hJ hJ₀ z hz hmax).2.trans (ht _ (hJ hz)))

/-- The limiting count, allowing arbitrary sets of observation times.
Only the preservation of double levels and the Prices hypotheses
remain external to this result. -/
theorem repeated_charge (p : Prices x S) {A : Set ℝ} (ha : A ⊆ Twice x S)
    {b : ℝ} (ht : ∀ t ∈ S, t ≤ b) :
    rate * volume.real A ≤ b := by
  have hr : 0 < rate := by norm_num [rate]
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

end Snitch.Repeated
