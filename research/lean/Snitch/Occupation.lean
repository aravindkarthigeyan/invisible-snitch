import Snitch.Split

/-! Reformulating the charge in round 29C in terms of occupation time.
We compress time outside the relevant levels. The use of a strictly
increasing regularization preserves distinct witnesses of double levels. -/
open MeasureTheory Set Filter
open Snitch.Crossings
open scoped Topology
noncomputable section
namespace Snitch.Occupation

def cum (A : Set ℝ) (t : ℝ) : ℝ := volume.real (A ∩ Iic t)

variable {A : Set ℝ} {s t : ℝ} {R : ℝ → ℝ} {F : ℝ}

lemma inc (h : IsCompact A) (hst : s ≤ t) :
    cum A t - cum A s = volume.real (Ioc s t ∩ A) := by
  have hm : A ∩ Iic s ⊆ A ∩ Iic t := inter_subset_inter_right _ (Iic_subset_Iic.mpr hst)
  have he : (A ∩ Iic t) \ (A ∩ Iic s) = Ioc s t ∩ A := by
    ext x
    simp only [Set.mem_sdiff,mem_inter_iff,mem_Iic,mem_Ioc]
    constructor
    · rintro ⟨⟨hx,ht⟩,hn⟩
      exact ⟨⟨lt_of_not_ge (fun hs => hn ⟨hx,hs⟩),ht⟩,hx⟩
    · rintro ⟨⟨hs,ht⟩,hx⟩
      exact ⟨⟨hx,ht⟩,fun h => hs.not_ge h.2⟩
  rw [← he, measureReal_sdiff hm (h.measurableSet.inter measurableSet_Iic)
    (measure_ne_top_of_subset inter_subset_left (h.measure_lt_top.ne))]
  rfl

lemma cum_mono (h : IsCompact A) : Monotone (cum A) := by
  intro a b hab
  rw [← sub_nonneg,inc h hab]
  exact measureReal_nonneg

lemma cum_slope (h : IsCompact A) (hst : s ≤ t) :
    cum A t - cum A s ≤ t-s := by
  rw [inc h hst]
  have he := measureReal_mono (μ := volume) (inter_subset_left (s := Ioc s t) (t := A))
    (by simp [Real.volume_Ioc])
  rwa [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hst)] at he

def Directed (F : ℝ) (R : ℝ → ℝ) :=
  ∀ ⦃s t⦄, s ≤ t → R t - R s ≤ t-s ∧ F*(R s - R t) ≤ t-s

lemma cum_directed (h : IsCompact A) (hf : 0 ≤ F) : Directed F (cum A) := by
  intro s t hst
  exact ⟨cum_slope h hst,(mul_nonpos_of_nonneg_of_nonpos hf
    (sub_nonpos.mpr (cum_mono h hst))).trans (sub_nonneg.mpr hst)⟩

lemma directed_lip (hf : 1 ≤ F) (hd : Directed F R) : LipschitzWith 1 R := by
  have help : ∀ a b, a ≤ b → |R a-R b| ≤ |a-b| := by
    intro a b hab
    obtain ⟨h₁,h₂⟩ := hd hab
    rw [abs_of_nonpos (sub_nonpos.mpr hab),abs_le]
    constructor
    · linarith
    · rcases le_total (R a) (R b) with h|h
      · linarith
      · linarith [mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr h)]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  exact (le_total x y).elim (help x y) (fun hy => by
    rw [abs_sub_comm (R x),abs_sub_comm x]
    exact help y x hy)

lemma compose {f g : ℝ → ℝ} (hf : 1 ≤ F) (h : Directed F f) (k : Directed F g) :
    Directed F (f ∘ g) := by
  intro s t hst
  simp only [Function.comp_apply]
  obtain ⟨h₁,h₂⟩ := k hst
  rcases le_total (g s) (g t) with a|a
  · exact ⟨(h a).1.trans h₁,(h a).2.trans h₁⟩
  · obtain ⟨k₁,k₂⟩ := h a
    constructor
    · rcases le_total (f (g t)) (f (g s)) with b|b
      · linarith
      · linarith [mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr a),
          mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr b)]
    · exact (mul_le_mul_of_nonneg_left k₁ (by linarith)).trans h₂

lemma cumulative_full (h : IsCompact A) (hne : A.Nonempty) :
    Icc 0 (volume.real A) ⊆ cum A '' A := by
  obtain ⟨a,ha⟩ := h.exists_isLeast hne
  obtain ⟨b,hb⟩ := h.exists_isGreatest hne
  have ha' : cum A a = 0 := by
    have hh : A ∩ Iic a ⊆ {a} := fun x hx => le_antisymm hx.2 (ha.2 hx.1)
    have hz : volume (A ∩ Iic a) = 0 := measure_mono_null hh (measure_singleton _)
    simp [cum,Measure.real,hz]
  have hb' : cum A b = volume.real A := by
    unfold cum
    rw [inter_eq_self_of_subset_left (show A ⊆ Iic b from fun _ hx => hb.2 hx)]
  have hc := (directed_lip le_rfl (cum_directed h (by norm_num : (0:ℝ) ≤ 1))).continuous
  intro y hy
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc (ha.2 hb.1) hc.continuousOn
    (show y ∈ Icc (cum A a) (cum A b) from by rwa [ha',hb'])
  obtain ⟨z,hz⟩ := (h.inter_right isClosed_Iic).exists_isGreatest
    (show (A ∩ Iic x).Nonempty from ⟨a,ha.1,hx.1⟩)
  have he : A ∩ Iic x = A ∩ Iic z := by
    exact Subset.antisymm (fun _ hw => ⟨hw.1,hz.2 hw⟩)
      (fun _ hw => ⟨hw.1,mem_Iic.mpr ((mem_Iic.mp hw.2).trans (mem_Iic.mp hz.1.2))⟩)
  refine ⟨z,hz.1.1,?_⟩
  unfold cum at hxe ⊢
  rwa [← he]

lemma local_cum (h : IsCompact A) (hs : s ∉ A) :
    cum A =ᶠ[𝓝 s] fun _ => cum A s := by
  obtain ⟨a,b,hm,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (h.isClosed.isOpen_compl.mem_nhds (show s ∈ Aᶜ from hs))
  filter_upwards [Ioo_mem_nhds hm.1 hm.2] with t ht
  have he : A ∩ Iic t = A ∩ Iic s := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx,hxt⟩
      exact ⟨hx,le_of_not_gt (fun hxs => hi
        ⟨hm.1.trans hxs,lt_of_le_of_lt hxt ht.2⟩ hx)⟩
    · rintro x ⟨hx,hxs⟩
      exact ⟨hx,le_of_not_gt (fun hxt => hi
        ⟨ht.1.trans hxt,lt_of_le_of_lt hxs hm.2⟩ hx)⟩
  unfold cum
  rw [he]

lemma deriv_bounds (hd : Directed F R) (x : ℝ) :
    deriv R x ≤ 1 ∧ -(F*deriv R x) ≤ 1 := by
  by_cases hx : DifferentiableAt ℝ R x
  · have h₁ : Monotone (fun t => t-R t) := by
      intro s t hst
      dsimp
      linarith [(hd hst).1]
    have h₂ : Monotone (fun t => t+F*R t) := by
      intro s t hst
      dsimp
      linarith [(hd hst).2]
    have h₃ := h₁.deriv_nonneg (x := x)
    have h₄ := h₂.deriv_nonneg (x := x)
    erw [((hasDerivAt_id' x).sub hx.hasDerivAt).deriv] at h₃
    erw [((hasDerivAt_id' x).add (hx.hasDerivAt.const_mul F)).deriv] at h₄
    constructor <;> linarith
  · simp [deriv_zero_of_not_differentiableAt hx]


variable {b : ℝ}

def track (R : ℝ → ℝ) (A : Set ℝ) (b : ℝ) := Icc 0 b ∩ R ⁻¹' A

lemma track_compact (hf : 1 ≤ F) (hd : Directed F R) (h : IsCompact A) :
    IsCompact (track R A b) :=
  isCompact_Icc.inter_right (h.isClosed.preimage (directed_lip hf hd).continuous)

lemma limit_inc (hf : 1 ≤ F) (hd : Directed F R) (h : IsCompact A)
    (hs : 0 ≤ s) (ht : t ≤ b) (hst : s ≤ t) :
    let f := cum A ∘ R
    up (f s) (f t) + F * up (f t) (f s) ≤
      cum (track R A b) t - cum (track R A b) s := by
  intro f
  let H := track R A b
  have hm : IsCompact H := track_compact hf hd h
  have hc : Directed F f := compose hf (cum_directed h (by linarith : 0 ≤ F)) hd
  have hv : AbsolutelyContinuousOnInterval f s t :=
    (directed_lip hf hc).lipschitzOnWith.absolutelyContinuousOnInterval
  let g := H.indicator (fun _ => (1:ℝ))
  have gi : IntervalIntegrable g volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    apply Integrable.indicator _ hm.measurableSet
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp intervalIntegrable_const
  have hg : (∫ x in s..t, g x) = cum H t - cum H s := by
    rw [inc hm hst, intervalIntegral.integral_of_le hst]
    unfold g
    rw [setIntegral_indicator hm.measurableSet, setIntegral_const,smul_eq_mul,mul_one]
  have hp : ∀ x ∈ Icc s t, deriv f x ≤ g x ∧ -(F*deriv f x) ≤ g x := by
    intro x hx
    by_cases hx' : x ∈ H
    · rw [show g x = 1 from Set.indicator_of_mem hx' _]
      exact deriv_bounds hc x
    · have hn : R x ∉ A := fun hy => hx' ⟨⟨hs.trans hx.1,hx.2.trans ht⟩,hy⟩
      have hl : f =ᶠ[𝓝 x] fun _ => cum A (R x) :=
        (local_cum h hn).comp_tendsto (directed_lip hf hd).continuous.continuousAt
      rw [hl.deriv_eq,deriv_const, show g x = 0 from Set.indicator_of_notMem hx' _]
      simp
  unfold Crossings.up
  rcases le_total (f s) (f t) with hl|hl
  · rw [max_eq_left (sub_nonneg.mpr hl),max_eq_right (sub_nonpos.mpr hl),mul_zero,add_zero]
    have hx := intervalIntegral.integral_mono_on hst hv.intervalIntegrable_deriv gi
      (fun x hx => (hp x hx).1)
    rwa [hv.integral_deriv_eq_sub,hg] at hx
  · rw [max_eq_right (sub_nonpos.mpr hl),max_eq_left (sub_nonneg.mpr hl),zero_add]
    have hx := intervalIntegral.integral_mono_on hst (hv.intervalIntegrable_deriv.const_mul F).neg
      gi (fun x hx => (hp x hx).2)
    change (∫ x in s..t, -(F * deriv f x)) ≤ (∫ x in s..t, g x) at hx
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,
      hv.integral_deriv_eq_sub,hg] at hx
    change F * (f s-f t) ≤ cum H t - cum H s
    linarith

lemma compress {f k : ℝ → ℝ} {L : ℝ} {Y : Set ℝ} (hl : 0 ≤ L) (hf : 0 ≤ F)
    (hk : StrictMonoOn k (Icc 0 b)) (hI : MapsTo k (Icc 0 b) (Icc 0 L))
    (hc : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, s ≤ t →
      up (f s) (f t) + F * up (f t) (f s) ≤ k t - k s)
    (hy : Y ⊆ Twice f (Icc 0 b)) :
    (1+F)*volume.real Y ≤ L := by
  let T := k '' Icc 0 b
  let X := f ∘ Function.invFunOn k (Icc 0 b)
  have hx : ∀ s ∈ Icc 0 b, X (k s) = f s := fun s hs =>
    congrArg f (hk.injOn.leftInvOn_invFunOn hs)
  have hT : T ⊆ Icc 0 L := hI.image_subset
  have hS : Slopes 1 F X T := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨r,hr,rfl⟩ har
    rw [hx _ ha,hx _ hr,one_mul]
    exact hc _ ha _ hr (le_of_not_gt (fun h => har.not_gt (hk hr ha h)))
  have hY : Y ⊆ Twice X T := by
    intro y h
    obtain ⟨a,ha,r,hr,har,h₁,h₂⟩ := hy h
    exact ⟨k a,⟨a,ha,rfl⟩,k r,⟨r,hr,rfl⟩,hk ha hr har,
      (hx _ ha).trans h₁,(hx _ hr).trans h₂⟩
  simpa using double_crossing hf (by norm_num) hl hT hS hY

theorem occupation (hb : 0 ≤ b) (hf : 1 ≤ F) (hd : Directed F R) (h : IsCompact A)
    (hy : A ⊆ Twice R (Icc 0 b)) :
    (1+F)*volume.real A ≤ volume.real (track R A b) := by
  rcases A.eq_empty_or_nonempty with e|hne
  · rw [e,measureReal_empty,mul_zero]
    exact measureReal_nonneg
  let H := track R A b
  have hm : IsCompact H := track_compact hf hd h
  have hv : Icc 0 (volume.real A) ⊆ Twice (cum A ∘ R) (Icc 0 b) := by
    intro y hh
    obtain ⟨x,hx,rfl⟩ := cumulative_full h hne hh
    obtain ⟨s,hs,t,ht,hs',h₁,h₂⟩ := hy hx
    exact ⟨s,hs,t,ht,hs',congrArg (cum A) h₁,congrArg (cum A) h₂⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/(b+1)
  have hp : 0 < δ := div_pos hε (by linarith)
  have hδ : δ*b ≤ ε := by
    unfold δ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < b+1)]
    linarith
  let k := fun s => cum H s + δ*s
  have hk : StrictMonoOn k (Icc 0 b) := by
    intro s _ t _ hst
    exact add_lt_add_of_le_of_lt (cum_mono hm hst.le) (mul_lt_mul_of_pos_left hst hp)
  have hl : MapsTo k (Icc 0 b) (Icc 0 (volume.real H+ε)) := by
    intro s hs
    refine ⟨add_nonneg measureReal_nonneg (mul_nonneg hp.le hs.1),add_le_add ?_
      ((mul_le_mul_of_nonneg_left hs.2 hp.le).trans hδ)⟩
    exact measureReal_mono inter_subset_left hm.measure_lt_top.ne
  have hc : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, s ≤ t →
      up ((cum A ∘ R) s) ((cum A ∘ R) t) + F * up ((cum A ∘ R) t) ((cum A ∘ R) s)
      ≤ k t - k s := by
    intro s hs t ht hst
    refine (limit_inc hf hd h hs.1 ht.2 hst).trans ?_
    change cum H t - cum H s ≤ cum H t + δ*t - (cum H s + δ*s)
    linarith [mul_le_mul_of_nonneg_left hst hp.le]
  have hz := compress (add_nonneg measureReal_nonneg hε.le) (by linarith : 0 ≤ F) hk hl hc hv
  rwa [Real.volume_real_Icc,sub_zero,max_eq_left measureReal_nonneg] at hz

theorem simultaneous {ι : Type*} (J : Finset ι) (R : ι → ℝ → ℝ) (A : ι → Set ℝ)
    (hb : 0 ≤ b) (hf : 1 ≤ F)
    (hd : ∀ i ∈ J, Directed F (R i)) (h : ∀ i ∈ J, IsCompact (A i))
    (hy : ∀ i ∈ J, A i ⊆ Twice (R i) (Icc 0 b))
    (dis : (↑J : Set ι).PairwiseDisjoint (fun i => track (R i) (A i) b)) :
    (1+F)*(∑ i ∈ J, volume.real (A i)) ≤ b := by
  have hs := Finset.sum_le_sum (s := J)
    (fun i hi => occupation hb hf (hd i hi) (h i hi) (hy i hi))
  have hk := fun i hi => track_compact (b := b) hf (hd i hi) (h i hi)
  rw [← Finset.mul_sum, ← measureReal_biUnion_finset dis
    (fun i hi => (hk i hi).measurableSet) (fun i hi => (hk i hi).measure_lt_top.ne)] at hs
  have hu : (⋃ i ∈ J, track (R i) (A i) b) ⊆ Icc 0 b := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    exact hi.1
  have hle := hs.trans (measureReal_mono hu (by simp [Real.volume_Icc]))
  rwa [Real.volume_real_Icc,sub_zero,max_eq_left hb] at hle

end Snitch.Occupation
