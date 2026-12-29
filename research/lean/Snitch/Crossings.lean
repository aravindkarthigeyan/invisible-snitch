import Snitch.Minorants
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Data.Finset.Sort

/-! Quantitative double crossings, with no hypothesis of continuity of the
assignment of hit times. A level is counted twice if attained at two
distinct times. This file only uses the directed two-label inequality. -/

open Set MeasureTheory
noncomputable section

namespace Snitch.Crossings

def up (x y : ℝ) := max (y - x) 0

variable {c F a b : ℝ} {T : Set ℝ} {R : ℝ → ℝ}

/-- The two slopes are different. The fall from y to x costs F times
the same increase. -/
def Slopes (c F : ℝ) (R : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
    up (R s) (R t) + F * up (R t) (R s) ≤ c * (t-s)

def U (R : ℝ → ℝ) (T : Set ℝ) : Set ℝ :=
  {y | ∃ s ∈ T, ∃ t ∈ T, s < t ∧ R s < y ∧ y < R t}

def D (R : ℝ → ℝ) (T : Set ℝ) : Set ℝ :=
  {y | ∃ s ∈ T, ∃ t ∈ T, s < t ∧ R t < y ∧ y < R s}

def Twice (R : ℝ → ℝ) (T : Set ℝ) : Set ℝ :=
  {y | ∃ s ∈ T, ∃ t ∈ T, s < t ∧ R s = y ∧ R t = y}

lemma open_both (R : ℝ → ℝ) (T : Set ℝ) : IsOpen (U R T ∩ D R T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨⟨s,hs,t,ht,hst,hsy,hyt⟩,⟨z,hz,w,hw,hzw,hwy,hyz⟩⟩
  refine Filter.mem_of_superset (Filter.inter_mem (Ioo_mem_nhds hsy hyt)
    (Ioo_mem_nhds hwy hyz)) ?_
  rintro x ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  exact ⟨⟨s,hs,t,ht,hst,h₁,h₂⟩,⟨z,hz,w,hw,hzw,h₃,h₄⟩⟩

private lemma below {S : Set ℝ} {y : ℝ} (hy : y ∈ S) (hx : y ≠ sInf S) :
    ∃ t ∈ S, t < y := by
  by_contra! h
  have hleast : IsLeast S y := ⟨hy, fun z hz => h z hz⟩
  exact hx hleast.csInf_eq.symm

private lemma above {S : Set ℝ} {y : ℝ} (hy : y ∈ S) (hx : y ≠ sSup S) :
    ∃ t ∈ S, y < t := by
  by_contra! h
  have hgreatest : IsGreatest S y := ⟨hy, fun z hz => h z hz⟩
  exact hx hgreatest.csSup_eq.symm

/-- Only four extremal values per rational cut need to be discarded. -/
lemma twice_exception (R : ℝ → ℝ) (T : Set ℝ) :
    volume (Twice R T) ≤ volume (U R T ∩ D R T) := by
  let A := fun q : ℚ => R '' (T ∩ Iio (q:ℝ))
  let B := fun q : ℚ => R '' (T ∩ Ioi (q:ℝ))
  let bad := range (fun q => sInf (A q)) ∪ range (fun q => sSup (A q)) ∪
    range (fun q => sInf (B q)) ∪ range (fun q => sSup (B q))
  have hbad : bad.Countable :=
    (((countable_range _).union (countable_range _)).union
      (countable_range _)).union (countable_range _)
  have hsub : Twice R T ⊆ (U R T ∩ D R T) ∪ bad := by
    rintro y ⟨s,hs,t,ht,hst,es,et⟩
    obtain ⟨q,hsq,hqt⟩ := exists_rat_btwn hst
    by_cases hy : y ∈ bad
    · exact Or.inr hy
    left
    have ya : y ∈ A q := ⟨s,⟨hs,hsq⟩,es⟩
    have yb : y ∈ B q := ⟨t,⟨ht,hqt⟩,et⟩
    obtain ⟨_,⟨s₁,⟨h₁,l₁⟩,rfl⟩,p₁⟩ := below ya
      (fun e => hy (Or.inl (Or.inl (Or.inl ⟨q,e.symm⟩))))
    obtain ⟨_,⟨s₂,⟨h₂,l₂⟩,rfl⟩,p₂⟩ := above ya
      (fun e => hy (Or.inl (Or.inl (Or.inr ⟨q,e.symm⟩))))
    obtain ⟨_,⟨t₁,⟨h₃,l₃⟩,rfl⟩,p₃⟩ := below yb
      (fun e => hy (Or.inl (Or.inr ⟨q,e.symm⟩)))
    obtain ⟨_,⟨t₂,⟨h₄,l₄⟩,rfl⟩,p₄⟩ := above yb
      (fun e => hy (Or.inr ⟨q,e.symm⟩))
    change s₁ < (q:ℝ) at l₁
    change s₂ < (q:ℝ) at l₂
    change (q:ℝ) < t₁ at l₃
    change (q:ℝ) < t₂ at l₄
    exact ⟨⟨s₁,h₁,t₂,h₄,l₁.trans l₄,p₁,p₄⟩, ⟨s₂,h₂,t₁,h₃,l₂.trans l₃,p₃,p₂⟩⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hbad.measure_zero _, add_zero]

private lemma cover_step {f : ℕ → ℝ} {n i j : ℕ} {y : ℝ}
    (hij : i ≤ j) (hjn : j ≤ n) (hi : f i < y) (hj : y ≤ f j) :
    ∃ k < n, f k < y ∧ y ≤ f (k+1) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    exact False.elim (hi.not_ge (this.symm ▸ hj))
  | succ j ih =>
    have h : i ≤ j := by
      by_contra! he
      have : i = j+1 := by omega
      subst i
      exact hi.not_ge hj
    by_cases he : f j < y
    · exact ⟨j, by omega, he, hj⟩
    · exact ih h (by omega) (not_lt.mp he)

private lemma cover_down {f : ℕ → ℝ} {n i j : ℕ} {y : ℝ}
    (hij : i ≤ j) (hjn : j ≤ n) (hi : y < f i) (hj : f j < y) :
    ∃ k < n, f (k+1) < y ∧ y ≤ f k := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact False.elim (hi.not_ge hj.le)
  | succ j ih =>
    have h : i ≤ j := by
      by_contra! he
      have : i = j+1 := by omega
      subst i
      exact hi.not_ge hj.le
    by_cases he : f j < y
    · exact ih h (by omega) he
    · exact ⟨j, by omega, hj, not_lt.mp he⟩

/-- Finite weighted crossing count on the real line. -/
theorem polygon {n : ℕ} {f t : ℕ → ℝ} {A : Set ℝ}
    (hF : 0 ≤ F) (hd : ∀ k < n, up (f k) (f (k+1)) + F*up (f (k+1)) (f k) ≤
      c*(t (k+1)-t k))
    (hu : ∀ y ∈ A, ∃ i j : ℕ, i ≤ j ∧ j ≤ n ∧ f i < y ∧ y < f j)
    (hv : ∀ y ∈ A, ∃ i j : ℕ, i ≤ j ∧ j ≤ n ∧ y < f i ∧ f j < y) :
    (1+F)*volume.real A ≤ c*(t n-t 0) := by
  let X := fun k => Ioc (f k) (f (k+1))
  let Y := fun k => Ioc (f (k+1)) (f k)
  have hx : A ⊆ ⋃ k ∈ Finset.range n, X k := by
    intro y hy
    obtain ⟨i,j,hij,hjn,h₁,h₂⟩ := hu y hy
    obtain ⟨k,hk,hl,hr⟩ := cover_step hij hjn h₁ h₂.le
    exact mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,hl,hr⟩
  have hy : A ⊆ ⋃ k ∈ Finset.range n, Y k := by
    intro y hy
    obtain ⟨i,j,hij,hjn,h₁,h₂⟩ := hv y hy
    obtain ⟨k,hk,hl,hr⟩ := cover_down hij hjn h₁ h₂
    exact mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,hl,hr⟩
  have hX : volume.real A ≤ ∑ k ∈ Finset.range n, up (f k) (f (k+1)) := by
    have h := (measureReal_mono (μ := volume) hx (measure_biUnion_ne_top
      (s := (Finset.range n : Set ℕ)) (f := X) (Finset.range n).finite_toSet
      (fun _ _ => by simp [X,Real.volume_Ioc]))).trans
      (measureReal_biUnion_finset_le (Finset.range n) X)
    simpa only [X, Real.volume_real_Ioc, up] using h
  have hY : volume.real A ≤ ∑ k ∈ Finset.range n, up (f (k+1)) (f k) := by
    have h := (measureReal_mono (μ := volume) hy (measure_biUnion_ne_top
      (s := (Finset.range n : Set ℕ)) (f := Y) (Finset.range n).finite_toSet
      (fun _ _ => by simp [Y,Real.volume_Ioc]))).trans
      (measureReal_biUnion_finset_le (Finset.range n) Y)
    simpa only [Y, Real.volume_real_Ioc, up] using h
  have hsum := Finset.sum_le_sum (s := Finset.range n)
    (fun k hk => hd k (Finset.mem_range.mp hk))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub] at hsum
  rw [add_mul, one_mul]
  exact (add_le_add hX (mul_le_mul_of_nonneg_left hY hF)).trans hsum

private lemma finite_times {A : Set ℝ} (hF : 0 ≤ F) (hc : 0 ≤ c)
    (hT : T ⊆ Icc a b) (hR : Slopes c F R T)
    (S : Finset ℝ) (hn : S.Nonempty) (hS : (S : Set ℝ) ⊆ T)
    (hA : A ⊆ U R S ∩ D R S) :
    (1+F)*volume.real A ≤ c*(b-a) := by
  let n := S.card - 1
  have hpos := Finset.card_pos.mpr hn
  have he : S.card = n+1 := by unfold n; omega
  let t : ℕ → ℝ := fun i => S.orderEmbOfFin he ⟨min i n,by omega⟩
  have ht : ∀ i, t i ∈ T := fun i => hS (S.orderEmbOfFin_mem he _)
  have hm : Monotone t := by
    intro i j hij
    apply (S.orderEmbOfFin he).monotone
    exact show min i n ≤ min j n from min_le_min hij le_rfl
  have hh : ∀ s ∈ (S : Set ℝ), ∃ i : ℕ, i ≤ n ∧ t i = s := by
    intro s hs
    rw [← S.range_orderEmbOfFin he] at hs
    obtain ⟨i,rfl⟩ := hs
    refine ⟨i.val,Nat.le_of_lt_succ i.isLt,?_⟩
    unfold t
    exact congrArg (S.orderEmbOfFin he)
      (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))
  refine le_trans (polygon (A := A) (n := n) (t := t) (f := fun i => R (t i)) hF
    (fun k _ => hR _ (ht k) _ (ht (k+1)) (hm (Nat.le_succ k))) ?_ ?_)
      (mul_le_mul_of_nonneg_left (sub_le_sub (hT (ht n)).2 (hT (ht 0)).1) hc)
  · intro y hy
    obtain ⟨s,hs,z,hz,hsz,hsy,hyz⟩ := (hA hy).1
    obtain ⟨i,_,rfl⟩ := hh s hs
    obtain ⟨j,hj,rfl⟩ := hh z hz
    exact ⟨i,j,(lt_of_not_ge (fun h => hsz.not_ge (hm h))).le,hj,hsy,hyz⟩
  · intro y hy
    obtain ⟨s,hs,z,hz,hsz,hzy,hys⟩ := (hA hy).2
    obtain ⟨i,_,rfl⟩ := hh s hs
    obtain ⟨j,hj,rfl⟩ := hh z hz
    exact ⟨i,j,(lt_of_not_ge (fun h => hsz.not_ge (hm h))).le,hj,hys,hzy⟩

theorem compact_crossings {A : Set ℝ} (hF : 0 ≤ F) (hc : 0 ≤ c) (hab : a ≤ b)
    (hT : T ⊆ Icc a b) (hR : Slopes c F R T) (hA : A ⊆ U R T ∩ D R T)
    (hK : IsCompact A) : (1+F)*volume.real A ≤ c*(b-a) := by
  classical
  rcases A.eq_empty_or_nonempty with e | ⟨y,hy⟩
  · rw [e, measureReal_empty, mul_zero]
    exact mul_nonneg hc (sub_nonneg.mpr hab)
  have hu : ∀ x : A, ∃ s ∈ T, ∃ t ∈ T, s < t ∧ R s < x.val ∧ x.val < R t :=
    fun x => (hA x.property).1
  have hd : ∀ x : A, ∃ s ∈ T, ∃ t ∈ T, s < t ∧ R t < x.val ∧ x.val < R s :=
    fun x => (hA x.property).2
  choose l hl r hr hu using hu
  choose u hu' v hv hd using hd
  let W := fun x => Ioo (R (l x)) (R (r x)) ∩ Ioo (R (v x)) (R (u x))
  have hw : A ⊆ ⋃ x, W x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,(hu ⟨x,hx⟩).2,(hd ⟨x,hx⟩).2⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover W
    (fun _ => isOpen_Ioo.inter isOpen_Ioo) hw
  let S := J.image l ∪ J.image r ∪ J.image u ∪ J.image v
  obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (hJ hy)
  have hne : S.Nonempty := ⟨l x, by
    simp only [S, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))⟩
  have hS : (S : Set ℝ) ⊆ T := by
    intro z hz
    simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with ((⟨w,_,rfl⟩|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩
    · exact hl w
    · exact hr w
    · exact hu' w
    · exact hv w
  apply finite_times hF hc hT hR S hne hS
  intro z hz
  obtain ⟨w,hw,⟨h₁,h₂⟩⟩ := mem_iUnion₂.mp (hJ hz)
  refine ⟨⟨l w,?_,r w,?_,(hu w).1,h₁⟩,⟨u w,?_,v w,?_,(hd w).1,h₂⟩⟩
  all_goals simp only [S, Finset.mem_coe, Finset.mem_union]
  · exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨w,hw,rfl⟩)))
  · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨w,hw,rfl⟩)))
  · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨w,hw,rfl⟩))
  · exact Or.inr (Finset.mem_image.mpr ⟨w,hw,rfl⟩)

/-- Arbitrary sets of distinct hit times, with a real observation attached
to each. No measurability or continuity of the time set is required. -/
theorem double_crossing {A : Set ℝ} (hF : 0 ≤ F) (hc : 0 ≤ c) (hab : a ≤ b)
    (hT : T ⊆ Icc a b) (hR : Slopes c F R T) (hA : A ⊆ Twice R T) :
    (1+F)*volume.real A ≤ c*(b-a) := by
  have hpos : 0 < 1+F := by linarith
  have hp : 0 ≤ c*(b-a)/(1+F) := div_nonneg (mul_nonneg hc (sub_nonneg.mpr hab)) hpos.le
  have hu : volume (U R T ∩ D R T) ≤ ENNReal.ofReal (c*(b-a)/(1+F)) := by
    by_contra! h
    obtain ⟨K,hK,hcpt,hlt⟩ := (open_both R T).exists_lt_isCompact h
    have h' := compact_crossings hF hc hab hT hR hK hcpt
    have H := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hcpt.measure_lt_top (μ := volume)).ne).mpr hlt
    rw [ENNReal.toReal_ofReal hp] at H
    have hdiv := (div_lt_iff₀ hpos).mp H
    unfold Measure.real at h'
    linarith
  have htop := (measure_mono hA).trans ((twice_exception R T).trans hu)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htop
  rw [ENNReal.toReal_ofReal hp] at hreal
  rw [mul_comm]
  exact (le_div_iff₀ hpos).mp hreal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : ℝ → E} {v : ℝ}

/-- The actual pursuit inequality (15.2). R on the time set is the range
at observation time a. S t is the trajectory whose exact first hit is t. -/
theorem double_range_charge {A : Set ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hT : T ⊆ Icc a b)
    (hH : LipschitzOnWith 1 H (Icc 0 b)) (S : ℝ → ℝ → E)
    (hS : ∀ t ∈ T, Hit v H (S t) t)
    (hA : A ⊆ Twice (fun t => ‖S t a - H a‖) T) :
    (1+chordWeight v (-1))*volume.real A ≤ (1-v)*(b-a) := by
  apply double_crossing (chordWeight_pos _ _).le (sub_nonneg.mpr hv') hab hT _ hA
  intro s hs t ht hst
  have h := oriented_radial hv hv' (hS s hs) (hS t ht)
    (hH.mono (Icc_subset_Icc_right (hT ht).2)) hst ha (hT hs).1
  unfold radialRate at h
  unfold up
  rcases le_total ‖S s a - H a‖ ‖S t a - H a‖ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
    rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
    rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
    linarith

end Snitch.Crossings
