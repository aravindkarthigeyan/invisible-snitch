import Snitch.Minorants
open Set
noncomputable section
namespace Snitch.Coupled

variable {v y x a : ℝ}

def interceptAt (v y : ℝ) := chordWeight v y / (1 - v*y*chordS y)
def tilt (v y : ℝ) := interceptAt v y * (v * chordS y)
def radial (v y : ℝ) := (chordWeight v (-1) - interceptAt v y - tilt v y)/2
def boundary (v y : ℝ) := (chordWeight v (-1) - interceptAt v y + tilt v y)/2
def ratio (v y : ℝ) := (y*chordWeight v (-1) + chordWeight v y)/(1+y)

lemma pos (hv : 0 ≤ v) (hv' : v ≤ 1) : 0 < interceptAt v y :=
  div_pos (chordWeight_pos _ _) (chordDen hv hv' _)

lemma tangent_cover (hv : 0 ≤ v) (hv' : v ≤ 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    interceptAt v y - tilt v y*x ≤ chordWeight v x := by
  have ha := hy.1
  have hb := hx.1
  have h : lineRatio v 1 (v*chordS y) x ≤ lineRatio v 1 (v*chordS y) y := by
    rcases le_total x y with hxy|hyx
    · exact lineRatio_mono (a := x) (b := y) (A := 1) (L := v*chordS y) hv hv'
        (fun t ht => by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (chordS_le (by nlinarith [ht.1,ht.2])) hv)
        ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy
    · exact lineRatio_anti (a := y) (b := x) (A := 1) (L := v*chordS y) hv hv'
        (fun t ht => by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (chordS_le (by nlinarith [ht.1])) hv)
        ⟨le_rfl,hyx⟩ ⟨hyx,le_rfl⟩ hyx
  rw [lineRatio,lineRatio,div_le_div_iff₀ (chordWeight_pos _ _) (chordWeight_pos _ _)] at h
  rw [show interceptAt v y - tilt v y * x = ((1 - v*chordS y*x)*chordWeight v y) /
    (1-v*y*chordS y) by unfold tilt interceptAt; ring,div_le_iff₀ (chordDen hv hv' _)]
  convert h using 1
  ring

lemma chord_cover (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : 0 ≤ a)
    (h₀ : a ≤ chordWeight v 0) (hx : x ∈ Icc (-1:ℝ) 0) :
    a - (chordWeight v (-1)-a)*x ≤ chordWeight v x := by
  suffices H : lineRatio v a (chordWeight v (-1)-a) x ≤ 1 by
    rw [lineRatio,div_le_iff₀ (chordWeight_pos _ _),one_mul] at H
    exact H
  have hl := hx.1
  have hr := hx.2
  rcases le_total (a * (v * chordS x)) (chordWeight v (-1)-a) with he|he
  · have h := lineRatio_anti (a := -1) (b := x) (A := a) (L := chordWeight v (-1)-a)
      hv hv' (fun t ht => le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (chordS_le (by nlinarith [ht.2])) hv) ha) he)
    refine (h ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl).trans ?_
    rw [lineRatio,div_le_iff₀ (chordWeight_pos _ _)]
    linarith
  · have h := lineRatio_mono (a := x) (b := 0) (A := a) (L := chordWeight v (-1)-a)
      hv hv' (fun t ht => he.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (chordS_le (by nlinarith [ht.1,ht.2])) hv) ha))
    refine (h ⟨le_rfl,hr⟩ ⟨hr,le_rfl⟩ hr).trans ?_
    rw [lineRatio,div_le_iff₀ (chordWeight_pos _ _)]
    linarith

theorem minorant (hv : 0 ≤ v) (hv' : v ≤ 1) (hy : y ∈ Icc (0:ℝ) 1) (hx : |x| ≤ 1) :
    interceptAt v y + radial v y * |x| - boundary v y*x ≤ chordWeight v x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    unfold radial boundary
    linarith [tangent_cover hv hv' hy (show x ∈ Icc (0:ℝ) 1 from ⟨h,hr⟩)]
  · have h0 := tangent_cover hv hv' hy (left_mem_Icc.mpr zero_le_one)
    simp only [mul_zero,sub_zero] at h0
    rw [abs_of_nonpos h]
    unfold radial boundary
    linarith [chord_cover hv hv' (pos hv hv').le h0 ⟨hl,h⟩]

theorem boundary_cost (hv : 0 ≤ v) (hv' : v ≤ 1) :
    boundary v y ≤ interceptAt v y + radial v y := by
  have h := mul_le_of_le_one_right (pos (y := y) hv hv').le (slopeRatio_bounds hv hv' y).2
  unfold boundary radial tilt
  unfold slopeRatio at h
  linarith

theorem optimizing_identity (hv : 0 ≤ v) (hv' : v ≤ 1) (hy : 0 ≤ y) :
    ratio v y - interceptAt v y = (2 * radial v y) * (y/(1+y)) := by
  have h := chordDen hv hv' y
  have h' : 0 < 1 + y := by positivity
  unfold ratio radial tilt interceptAt
  generalize he : 1-v*y*chordS y = g at h ⊢
  field_simp
  rw [← he]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H S Q : ℝ → E} {s t : ℝ}

theorem combined_pair (hv : 0 ≤ v) (hv' : v ≤ 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hp : Hit v H S a) (hq : Hit v H Q t) (hH : LipschitzOnWith 1 H (Icc 0 t))
    (hat : a ≤ t) (hs : 0 ≤ s) (hsa : s ≤ a) :
    interceptAt v y * ‖Q s - S s‖ + radial v y * |‖Q s - H s‖ - ‖S s - H s‖| -
    boundary v y * (‖Q s - H s‖ - ‖S s - H s‖) ≤ (1-v)*(t-a) := by
  have h := ordered_separation hv hv' hp hq hH hat hs hsa
  unfold orderedCost at h
  by_cases he : Q s = S s
  · simpa [he] using h
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hq' := abs_norm_sub_norm_le (Q s - H s) (S s - H s)
  rw [sub_sub_sub_cancel_right] at hq'
  have h' := mul_le_mul_of_nonneg_left (minorant hv hv' hy (chordQ_le hd hq')) hd.le
  refine le_trans (le_of_eq ?_) (h'.trans h)
  rw [chordQ, abs_div, abs_of_pos hd]
  field_simp

end Snitch.Coupled
