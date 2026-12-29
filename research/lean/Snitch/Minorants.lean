import Snitch.Ordered

open Set
noncomputable section
namespace Snitch

variable {v m x a b L A : ℝ}

def lineRatio (v A L x : ℝ) := (A - L*x) / chordWeight v x

lemma lineRatio_deriv (hv : 0 ≤ v) (hv' : v ≤ 1) (A L x : ℝ) :
    HasDerivAt (lineRatio v A L) ((A*(v*chordS x)-L) /
      (chordWeight v x * (1 - v*x*chordS x))) x := by
  have hf := chordWeight_pos v x
  have hg := chordDen hv hv' x
  have hd := (((hasDerivAt_id' x).const_mul L).const_sub A).div
    (chordWeight_deriv hv hv' x) hf.ne'
  convert hd using 1
  · rfl
  simp only [chordRate, mul_one]
  generalize hge : 1 - v*x*chordS x = g at hg ⊢
  field_simp
  rw [← hge]
  ring

lemma lineRatio_mono (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h : ∀ x ∈ Ioo a b, L ≤ A*(v*chordS x)) :
    MonotoneOn (lineRatio v A L) (Icc a b) := by
  have hd := lineRatio_deriv hv hv' A L
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]
  intro x hx
  rw [(hd x).deriv]
  exact div_nonneg (sub_nonneg.mpr (h x hx)) (mul_pos (chordWeight_pos _ _) (chordDen hv hv' _)).le

lemma lineRatio_anti (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h : ∀ x ∈ Ioo a b, A*(v*chordS x) ≤ L) :
    AntitoneOn (lineRatio v A L) (Icc a b) := by
  have hd := lineRatio_deriv hv hv' A L
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]
  intro x hx
  rw [(hd x).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h x hx))
    (mul_pos (chordWeight_pos _ _) (chordDen hv hv' _)).le

lemma chordS_bound (x : ℝ) : chordS x ≤ 1 :=
  Real.sqrt_le_one.mpr (by linarith [sq_nonneg x])

lemma chordS_le {x y : ℝ} (h : y^2 ≤ x^2) : chordS x ≤ chordS y :=
  Real.sqrt_le_sqrt (sub_le_sub_left h 1)

def balanced (v m : ℝ) : Prop :=
  m ∈ Icc (0:ℝ) 1 ∧
  lineRatio v 1 (v * chordS m) (-1) = lineRatio v 1 (v * chordS m) m

def slopeRatio (v m : ℝ) := v * chordS m
def intercept (v m : ℝ) := chordWeight v (-1) / (1 + slopeRatio v m)
def radialRate (v : ℝ) := (1+chordWeight v (-1))/2

lemma exists_balanced (hv : 0 ≤ v) (hv' : v ≤ 1) : ∃ m, balanced v m := by
  let G := fun m : ℝ => lineRatio v 1 (v*chordS m) (-1) - lineRatio v 1 (v*chordS m) m
  have hg : Continuous G := by
    have hf := (chordWeight_smooth hv hv').continuous
    have hs : Continuous chordS := by unfold chordS; fun_prop
    have hfn : ∀ x, chordWeight v x ≠ 0 := fun x => (chordWeight_pos _ _).ne'
    unfold G lineRatio
    exact ((continuous_const.sub ((continuous_const.mul hs).mul continuous_const)).div
      continuous_const (fun _ => hfn _)).sub
      ((continuous_const.sub ((continuous_const.mul hs).mul continuous_id')).div hf hfn)
  have h0 : 0 ≤ G 0 := by
    have h := lineRatio_anti (a := -1) (b := 0) (A := 1) (L := v) hv hv'
      (fun x _ => by simpa using mul_le_mul_of_nonneg_left (chordS_bound x) hv)
    have h' := h (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
    simpa [G, chordS] using sub_nonneg.mpr h'
  have h1 : G 1 ≤ 0 := by
    have h := lineRatio_mono (a := -1) (b := 1) (A := 1) (L := 0) hv hv'
      (fun x _ => by unfold chordS; positivity)
    have h' := h (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
    simpa [G, chordS] using sub_nonpos.mpr h'
  obtain ⟨m,hm,he⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn (show (0:ℝ) ∈ _ from ⟨h1,h0⟩)
  exact ⟨m,hm,sub_eq_zero.mp he⟩

lemma lineRatio_max (hv : 0 ≤ v) (hv' : v ≤ 1) (hm : balanced v m)
    (hx : |x| ≤ 1) :
    lineRatio v 1 (v*chordS m) x ≤ lineRatio v 1 (v*chordS m) (-1) := by
  have h₀ := hm.1.1
  have h₁ := hm.1.2
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  by_cases he : x ≤ -m
  · have h := lineRatio_anti (a := -1) (b := -m) (A := 1) (L := v*chordS m) hv hv'
      (fun y hy => by
        rw [one_mul]
        apply mul_le_mul_of_nonneg_left _ hv
        exact chordS_le (by nlinarith [hy.2]))
    exact h ⟨le_rfl, hl.trans he⟩ ⟨hl,he⟩ hl
  rw [hm.2]
  by_cases hm' : x ≤ m
  · have h := lineRatio_mono (a := -m) (b := m) (A := 1) (L := v*chordS m) hv hv'
      (fun y hy => by
        rw [one_mul]
        apply mul_le_mul_of_nonneg_left _ hv
        exact chordS_le (by nlinarith [hy.1,hy.2]))
    exact h ⟨(not_le.mp he).le,hm'⟩ ⟨by linarith, le_rfl⟩ hm'
  have h := lineRatio_anti (a := m) (b := 1) (A := 1) (L := v*chordS m) hv hv'
    (fun y hy => by
      rw [one_mul]
      apply mul_le_mul_of_nonneg_left _ hv
      exact chordS_le (by nlinarith [hy.1]))
  exact h ⟨le_rfl,h₁⟩ ⟨(not_le.mp hm').le,hr⟩ (not_le.mp hm').le

lemma slopeRatio_bounds (hv : 0 ≤ v) (hv' : v ≤ 1) (m : ℝ) :
    0 ≤ slopeRatio v m ∧ slopeRatio v m ≤ 1 := by
  exact ⟨mul_nonneg hv (Real.sqrt_nonneg _), (mul_le_of_le_one_right hv (chordS_bound m)).trans hv'⟩

lemma intercept_pos (hv : 0 ≤ v) (m : ℝ) : 0 < intercept v m :=
  div_pos (chordWeight_pos _ _) (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hv (Real.sqrt_nonneg _)))

theorem affine_minorant (hv : 0 ≤ v) (hv' : v ≤ 1) (hm : balanced v m)
    (hx : |x| ≤ 1) :
    intercept v m - (intercept v m * slopeRatio v m) * x ≤ chordWeight v x := by
  have h := lineRatio_max hv hv' hm hx
  unfold lineRatio at h
  rw [mul_neg_one, sub_neg_eq_add, div_le_div_iff₀ (chordWeight_pos _ _) (chordWeight_pos _ _)] at h
  have hpos := add_pos_of_pos_of_nonneg zero_lt_one (slopeRatio_bounds hv hv' m).1
  rw [show intercept v m - intercept v m * slopeRatio v m * x =
    (1 - slopeRatio v m * x) * chordWeight v (-1) / (1 + slopeRatio v m) by
      unfold intercept; ring, div_le_iff₀ hpos, mul_comm (chordWeight v x)]
  exact h

lemma intercept_ge_one (hv : 0 ≤ v) (hv' : v ≤ 1) (hm : balanced v m) :
    1 ≤ intercept v m := by
  have ha := hm.1.1
  have hb := hm.1.2
  have h := hm.2
  unfold lineRatio at h
  rw [mul_neg_one, sub_neg_eq_add, div_eq_div_iff (chordWeight_pos _ _).ne'
    (chordWeight_pos _ _).ne'] at h
  have hfm : 1 ≤ chordWeight v m := by
    apply Real.one_le_exp_iff.mpr
    apply intervalIntegral.integral_nonneg hb
    intro x _
    exact div_nonneg (mul_nonneg hv (Real.sqrt_nonneg _)) (chordDen hv hv' _).le
  have hr := (slopeRatio_bounds hv hv' m).1
  have hpos := add_pos_of_pos_of_nonneg zero_lt_one hr
  rw [intercept, le_div_iff₀ hpos, one_mul]
  calc
    _ ≤ (1 + v*chordS m) * chordWeight v m := le_mul_of_one_le_right hpos.le hfm
    _ = _ := h
    _ ≤ _ := mul_le_of_le_one_left (chordWeight_pos _ _).le
      (sub_le_self _ (mul_nonneg hr ha))

lemma radialRate_ge_one (hv : 0 ≤ v) (hv' : v ≤ 1) : 1 ≤ radialRate v := by
  have hf : 1 ≤ chordWeight v (-1) := by
    apply Real.one_le_exp_iff.mpr
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x _
    exact div_nonneg (mul_nonneg hv (Real.sqrt_nonneg _)) (chordDen hv hv' _).le
  unfold radialRate
  linarith

theorem radial_minorant (hv : 0 ≤ v) (hv' : v ≤ 1) (hx : |x| ≤ 1) :
    radialRate v * |x| - (radialRate v - 1)*x ≤ chordWeight v x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  by_cases hx' : 0 ≤ x
  · have h := lineRatio_mono (a := -1) (b := 1) (A := 0) (L := -1) hv hv'
      (fun _ _ => by simp)
    have h' := h ⟨hl,hr⟩ ⟨by norm_num,le_rfl⟩ hr
    simp only [lineRatio, neg_one_mul, sub_neg_eq_add, zero_add, chordWeight_one, div_one,
      div_le_iff₀ (chordWeight_pos _ _)] at h'
    rw [abs_of_nonneg hx']
    linarith
  · have h := lineRatio_anti (a := -1) (b := 1) (A := 0) (L := 1) hv hv'
      (fun _ _ => by simp)
    have h' := h ⟨le_rfl,by norm_num⟩ ⟨hl,hr⟩ hl
    simp only [lineRatio, one_mul, zero_sub, neg_neg, div_le_div_iff₀
      (chordWeight_pos _ _) (chordWeight_pos _ _)] at h'
    rw [abs_of_neg (not_le.mp hx')]
    unfold radialRate
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H S Q : ℝ → E} {s : ℝ}

theorem oriented_affine (hv : 0 ≤ v) (hv' : v ≤ 1) (hm : balanced v m)
    (hp : Hit v H S a) (hq : Hit v H Q b) (hH : LipschitzOnWith 1 H (Icc 0 b))
    (hab : a ≤ b) (hs : 0 ≤ s) (hsa : s ≤ a) :
    intercept v m * ‖Q s - S s‖ - intercept v m * slopeRatio v m *
      (‖Q s - H s‖ - ‖S s - H s‖) ≤ (1-v)*(b-a) := by
  have h := ordered_separation hv hv' hp hq hH hab hs hsa
  unfold orderedCost at h
  by_cases he : Q s = S s
  · simpa [he] using h
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hq' := abs_norm_sub_norm_le (Q s - H s) (S s - H s)
  rw [sub_sub_sub_cancel_right] at hq'
  have h' := mul_le_mul_of_nonneg_left (affine_minorant hv hv' hm (chordQ_le hd hq')) hd.le
  refine le_trans (le_of_eq ?_) (h'.trans h)
  unfold chordQ
  field_simp

theorem oriented_radial (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hp : Hit v H S a) (hq : Hit v H Q b) (hH : LipschitzOnWith 1 H (Icc 0 b))
    (hab : a ≤ b) (hs : 0 ≤ s) (hsa : s ≤ a) :
    radialRate v * |‖Q s - H s‖ - ‖S s - H s‖| - (radialRate v - 1) *
      (‖Q s - H s‖ - ‖S s - H s‖) ≤ (1-v)*(b-a) := by
  have h := ordered_separation hv hv' hp hq hH hab hs hsa
  unfold orderedCost at h
  by_cases he : Q s = S s
  · simpa [he] using h
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hq' := abs_norm_sub_norm_le (Q s - H s) (S s - H s)
  rw [sub_sub_sub_cancel_right] at hq'
  have h' := mul_le_mul_of_nonneg_left (radial_minorant hv hv' (chordQ_le hd hq')) hd.le
  refine le_trans (le_of_eq ?_) (h'.trans h)
  rw [chordQ, abs_div, abs_of_pos hd]
  field_simp

end Snitch
