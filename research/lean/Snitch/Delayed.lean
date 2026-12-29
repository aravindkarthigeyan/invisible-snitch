import Snitch.Split

/-! Round 31. The chronological double-level estimate after removing
0.84 d units of time from the beginning. The old dual inequality keeps
its original time, so a single terminal debit is needed. -/
open MeasureTheory Set Snitch.Crossings
noncomputable section
namespace Snitch.Delayed

def rate : ℝ := 379919/44150
def W : ℝ := 17073/22075
def debit : ℝ := 0.84-W

structure Prices (x : ℝ → ℝ) (S : Set ℝ) (d : ℝ) : Prop where
  pd : 0 ≤ d
  base : 0 ∈ S
  zero : x 0 = 0
  pos : ∀ i ∈ S, 0 ≤ x i
  close : ∀ i ∈ S, x i ≤ i
  rise : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j - x i ≤ j-i
  dual : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j ≤ x i →
    8.784*(x i-x j)-0.35*(i+0.84*d-x i) ≤ j-i
  turn : ∀ k ∈ S, ∀ i ∈ S, ∀ j ∈ S, k < i → i ≤ j → x k ≤ x j → x j ≤ x i →
    x i-x k + 7.26*(x i-x j) ≤ j-k

variable {S : Set ℝ} {x : ℝ → ℝ} {d : ℝ}

lemma synthetic {M m i j : ℝ} (hmm : m ≤ M) (h : M+0.16*d ≤ i)
    (hr : 6.1336*(M-m) ≤ j-i)
    (hd : 8.784*(M-m)-0.35*(i+0.84*d-M) ≤ j-i) :
    M+7.26*(M-m) ≤ j := by linarith

lemma step {i j k z L L' M m Y Z : ℝ}
    (hM : L ≤ M) (hL : L ≤ L'+(M-m))
    (hp : Y+8.26*L' ≤ k)
    (hr : M-Y ≤ i-k)
    (ht : M-Y+7.26*(M-m) ≤ j-k)
    (hz : j ≤ z) (hZ : Z-m ≤ z-j)
    (hd : 8.784*(M-m)-0.35*(i+0.84*d-M) ≤ j-i) :
    Z+8.26*L ≤ z ∧ rate*L ≤ z+debit*d := by
  unfold rate debit W
  constructor <;> linarith

lemma finite_step (p : Prices x S d) (J : Finset ℝ)
    (hJ : (J : Set ℝ) ⊆ S) (h : (0:ℝ) ∈ J)
    (z : ℝ) (hz : z ∈ J) (he : ∀ t ∈ J, t ≤ z) :
    x z+8.26*volume.real (D x J) ≤ z ∧ rate*volume.real (D x J) ≤ z+debit*d := by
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
      unfold rate debit W
      constructor <;> linarith [p.pd]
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
    exact step hL hsum hp (p.rise _ (hJ hk') _ (hJ hi) hki.le)
      (p.turn _ (hJ hk') _ (hJ hi) _ (hJ hj') hki hij hkj (hM _ hj'))
      (he j hj') (p.rise _ (hJ hj') _ (hJ hz) (he _ hj'))
      (p.dual _ (hJ hi) _ (hJ hj') hij (hM _ hj'))

/-- Every compact subset of the strict downward levels admits a finite
selection of witness pairs. -/
lemma compact (p : Prices x S d) {A : Set ℝ} (hc : IsCompact A)
    (ha : A ⊆ D x S) {b : ℝ} (ht : ∀ t ∈ S, t ≤ b) :
    rate * volume.real A ≤ b + debit*d := by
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
  exact (mul_le_mul_of_nonneg_left hm ((by norm_num [rate]) : 0 ≤ rate)).trans
    ((finite_step p J hJ hJ₀ z hz hmax).2.trans (add_le_add_left (ht _ (hJ hz)) _))

/-- The limiting count, allowing arbitrary sets of observation times.
Only the preservation of double levels and the Prices hypotheses
remain external to this result. -/
theorem repeated_charge (p : Prices x S d) {A : Set ℝ} (ha : A ⊆ Twice x S)
    {b : ℝ} (ht : ∀ t ∈ S, t ≤ b) :
    rate * volume.real A ≤ b + debit*d := by
  have hr : 0 < rate := by norm_num [rate]
  have hr' : 0 ≤ (b+debit*d)/rate := div_nonneg (add_nonneg (ht _ p.base) (mul_nonneg (by norm_num [debit,W]) p.pd)) hr.le
  have hu : volume (U x S ∩ D x S) ≤ ENNReal.ofReal ((b+debit*d)/rate) := by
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


theorem shifted {A : Set ℝ} {T : ℝ}
    (pd : 0 ≤ d) (base : 0 ∈ S) (zero : x 0 = 0)
    (pos : ∀ i ∈ S, 0 ≤ x i)
    (delay : ∀ i ∈ S, 0 < i → x i+0.16*d ≤ i)
    (rise : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j-x i ≤ j-i)
    (fall : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j ≤ x i →
      6.1336*(x i-x j) ≤ j-i)
    (dual : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j ≤ x i →
      8.784*(x i-x j)-0.35*(i+0.84*d-x i) ≤ j-i)
    (turn : ∀ k ∈ S, ∀ i ∈ S, ∀ j ∈ S, 0 < k → k < i → i ≤ j →
      x k ≤ x j → x j ≤ x i → x i-x k+7.26*(x i-x j) ≤ j-k)
    (ha : A ⊆ Twice x S) (ht : ∀ t ∈ S, 0 ≤ t ∧ t+0.84*d ≤ T) :
    W*d + rate*volume.real A ≤ T := by
  have p : Prices x S d := by
    refine ⟨pd,base,zero,pos,?_,rise,dual,?_⟩
    · intro i hi
      linarith [rise 0 base i hi (ht i hi).1]
    intro k hk i hi j hj hki hij hkj hji
    rcases (ht k hk).1.eq_or_lt with he|he
    · subst k
      have hq := synthetic hji (delay i hi hki) (fall _ hi _ hj hij hji) (dual _ hi _ hj hij hji)
      linarith
    · exact turn _ hk _ hi _ hj he hki hij hkj hji
  have he := repeated_charge p ha (b := T-0.84*d) (fun t h => by linarith [(ht t h).2])
  unfold debit at he
  linarith

lemma range_count {a q L T : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (base : a+6.1336^2*q ≤ T)
    (branch : a/11.9 < L →
      ∃ d, (6.1336^2+6.1336)*q ≤ d-a ∧ W*d+rate*(L-a/11.9) ≤ T) :
    rate*L+33*q ≤ T := by
  unfold W rate at *
  norm_num at *
  rcases le_or_gt L (a/11.9) with h|h
  · norm_num at h
    linarith
  obtain ⟨d,hd,h'⟩ := branch (by norm_num at h; exact h)
  linarith

theorem final_lower {b T : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h : 2*rate*(b+Split.E*(1-b))+66*b ≤ T) :
    57.66+24*b < T := by
  have he := mul_le_mul_of_nonneg_right Split.E_lower.le (sub_nonneg.mpr hb')
  unfold rate at h
  linarith

end Snitch.Delayed
