import Snitch.Charge
import Mathlib.Analysis.Real.Pi.Bounds

/-! Part of round 29. The local angular barrier, order reversal forced by
two equal reciprocal clocks, and the last minimization. These results
do not take the compactness and analytic limiting arguments as axioms.
The required limiting facts are explicit hypotheses. -/
open Set MeasureTheory Real
noncomputable section

namespace Snitch.Split

/-- The loss in the angle inequality is a sum of squares. -/
theorem barrier {j U w : ℝ} (hv : U^2 + w^2 ≤ 1) (hj : j^2 < 1) :
    2*j*(w-j)/(1-j^2) ≤ 1-U := by
  have hp := Snitch.Turn.norm_linear (a := -(1-j^2)) (b := -(2*j)) (L := 1+j^2)
    hv (by positivity) (le_of_eq (by ring))
  rw [div_le_iff₀ (by linarith : 0 < 1-j^2)]
  linarith

/-- The differential inequality in the short transverse arc estimate. -/
theorem barrier_derivative {j U w v s c y : ℝ}
    (hv : U^2+w^2 ≤ 1) (hj : j^2 < 1) (h : j = v*s*c)
    (hc : s^2+c^2=1) (hy : y=2*s*c*(j-w)) :
    -v*y/(1-v^2*s^2*(1-s^2)) ≤ 1-U := by
  have hd : 1-v^2*s^2*(1-s^2) = 1-j^2 := by
    rw [show 1-s^2=c^2 by linarith,h]
    ring
  rw [hd, show -v*y=2*j*(w-j) by rw [hy,h]; ring]
  exact barrier hv hj

/-- A level tangent in a two-dimensional inverse chart. -/
theorem inverse_area (a b c d x y : ℝ) :
    ((a*x+c*y)*b - (b*x+d*y)*a)^2 +
    ((a*x+c*y)*d - (b*x+d*y)*c)^2 =
      (a*d-b*c)^2*(x^2+y^2) := by ring

section Clock
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {r s : Ω → ℝ} {G : Set Ω}

lemma order_witness (hm : μ Set.univ ≠ 0)
    (hr : Integrable (fun x => 1/r x) μ) (hs : Integrable (fun x => 1/s x) μ)
    (he : (∫ x, 1/r x ∂μ) = ∫ x, 1/s x ∂μ)
    (hg : ∀ᵐ x ∂μ, x ∈ G)
    (hp : ∀ x ∈ G, 0 < r x ∧ 0 < s x ∧ r x ≠ s x) :
    ∃ x ∈ G, r x < s x := by
  by_contra! h
  have hlt : ∀ᵐ x ∂μ, 0 < 1/s x - 1/r x := by
    filter_upwards [hg] with x hx
    obtain ⟨_,p,n⟩ := hp x hx
    exact sub_pos.mpr (one_div_lt_one_div_of_lt p (lt_of_le_of_ne (h x hx) n.symm))
  have hz : (fun x => 1/s x - 1/r x) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (hlt.mono (fun _ ht => ht.le)) (hs.sub hr)).mp
    rw [integral_sub hs hr,he,sub_self]
  have hc : ∀ᵐ _x ∂μ, False := by
    filter_upwards [hlt,hz] with x hx hz'
    exact hx.ne' hz'
  rw [ae_iff] at hc
  exact hm (by simpa using hc)

/-- Equal clock readings force both possible orders. Any reversal
amplifying the initial distance by F therefore prices the last distance. -/
theorem forced_reversal {F d D : ℝ} (hm : μ Set.univ ≠ 0)
    (hr : Integrable (fun x => 1/r x) μ) (hs : Integrable (fun x => 1/s x) μ)
    (he : (∫ x, 1/r x ∂μ) = ∫ x, 1/s x ∂μ)
    (hg : ∀ᵐ x ∂μ, x ∈ G)
    (hp : ∀ x ∈ G, 0 < r x ∧ 0 < s x ∧ r x ≠ s x)
    (hc : ∀ x ∈ G, ∀ y ∈ G, r x < s x → s y < r y → F*d ≤ D) :
    F*d ≤ D := by
  obtain ⟨x,hx,h₁⟩ := order_witness hm hr hs he hg hp
  obtain ⟨y,hy,h₂⟩ := order_witness hm hs hr he.symm hg (fun z hz =>
    ⟨(hp z hz).2.1,(hp z hz).1,(hp z hz).2.2.symm⟩)
  exact hc x hx y hy h₁ h₂
end Clock

def F := Real.exp (π / Real.sqrt 3)
def E := Real.exp (2*π/(3*Real.sqrt 3))

lemma sqrt3 : Real.sqrt 3 < 1.732051 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

set_option maxHeartbeats 800000 in
theorem F_lower : 6.1336 < F := by
  have h : 1.81379 ≤ π / Real.sqrt 3 := by
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
    linarith [Real.pi_gt_d6,sqrt3]
  refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr h)
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.81379) 14)
  norm_num [Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 800000 in
theorem E_lower : 3.35075 < E := by
  have h : 1.20919 ≤ 2*π/(3*Real.sqrt 3) := by
    rw [le_div_iff₀ (by positivity : 0 < 3*Real.sqrt 3)]
    linarith [Real.pi_gt_d6,sqrt3]
  refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr h)
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.20919) 14)
  norm_num [Finset.sum_range_succ,Nat.factorial]

/-- Once both limiting charges are obtained at the same b, no choice
of b is needed to get a universal rational lower coefficient. -/
theorem coefficient {b D : ℝ} (h₀ : 0 ≤ b) (h₁ : b ≤ 1)
    (generic : 2 * Charge.rate27 * (b+E*(1-b)) ≤ D)
    (special : 2*(1+F)*(F*b+E*(1-b)) ≤ D) :
    52.69 < D := by
  have hE := mul_le_mul_of_nonneg_right E_lower.le (sub_nonneg.mpr h₁)
  have hF := mul_le_mul_of_nonneg_right F_lower.le h₀
  have hB : 0 ≤ 6.1336*b + 3.35075*(1-b) := by linarith
  have h' : 2*(1+6.1336)*(6.1336*b+3.35075*(1-b)) ≤ D :=
    (mul_le_mul (by linarith [F_lower] : (2:ℝ)*(1+6.1336) ≤ 2*(1+F))
      (add_le_add hF hE) hB (by linarith [F_lower])).trans special
  unfold Charge.rate27 at generic
  linarith
end Snitch.Split
