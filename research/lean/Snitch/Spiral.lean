import Snitch.Magnify
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

noncomputable section

namespace Snitch.Spiral

open Real

def acc (ω r z σ : ℝ) := -z+σ*(σ/r-ω)

/-- Differentiation in the logarithmic clock gives the scalar acceleration
of the normalized radius. -/
lemma acceleration {U ω t : ℝ} {r θ : ℝ → ℝ}
    (hr : HasDerivAt r (1-r t-U*cos (θ t)) t)
    (hθ : HasDerivAt θ (U*sin (θ t)/r t-ω) t) :
    HasDerivAt (fun s => 1-r s-U*cos (θ s))
      (acc ω (r t) (1-r t-U*cos (θ t)) (U*sin (θ t))) t := by
  convert (hr.const_sub 1).sub (hθ.cos.const_mul U) using 1
  unfold acc
  ring

lemma gap (U r θ : ℝ) :
    (U*sin θ)^2 = U^2-(1-r-(1-r-U*cos θ))^2 := by
  have h := congrArg (fun x : ℝ => U^2*x) (sin_sq_add_cos_sq θ)
  linarith

/-- Characteristic polynomial in the logarithmic clock. -/
def poly (ω r q : ℝ) := q^2+(2-1/r)*q+1+ω^2-1/r
def plusRoot (ω r : ℝ) := 1/(2*r)-1+√((1/(2*r))^2-ω^2)
def minusRoot (ω r : ℝ) := 1/(2*r)-1-√((1/(2*r))^2-ω^2)

theorem root_pair {w R : ℝ} (hR : 0 < R) (hh : 0 ≤ (1/(2*R))^2-w^2) (q : ℝ) :
    poly w R q = (q-plusRoot w R)*(q-minusRoot w R) := by
  unfold poly plusRoot minusRoot
  have he : 1/(2*R) = (1/R)/2 := by field_simp
  rw [he] at hh ⊢
  linarith [Real.sq_sqrt hh]

/-- The dyadic choice k = 4 from the analytic construction. -/
def δ : ℝ := 1/16
def ω : ℝ := 15/16
def d : ℝ := 3/8*δ^2
def U2 : ℝ := (ω^2+d^2)/(1+ω^2)
def lo : ℝ := (1-d)/(1+ω^2)
def hi : ℝ := (1+d)/(1+ω^2)
def Δ : ℝ := hi-lo

theorem constants :
    0 < U2 ∧ U2 < 1 ∧ 0 < lo ∧ 0 < Δ ∧ hi < 1 ∧
    0 < (1/(2*lo))^2-ω^2 ∧ 0 < (1/(2*hi))^2-ω^2 := by
  norm_num [Δ, hi, lo, U2, d, ω, δ]

theorem rates :
    0 < plusRoot ω lo ∧ plusRoot ω lo < δ ∧ minusRoot ω lo < 0 ∧
    0 < -plusRoot ω hi ∧ -plusRoot ω hi < δ ∧ 6/5*δ < -minusRoot ω hi ∧
    7/5*plusRoot ω lo < -plusRoot ω hi := by
  have h₁ : 0 ≤ (1/(2*lo))^2-ω^2 := by norm_num [lo,d,ω,δ]
  have h₂ : 0 ≤ (1/(2*hi))^2-ω^2 := by norm_num [hi,d,ω,δ]
  have h₃ := Real.sq_sqrt h₁
  have h₄ := Real.sq_sqrt h₂
  have h₅ := Real.sqrt_nonneg ((1/(2*lo))^2-ω^2)
  have h₆ := Real.sqrt_nonneg ((1/(2*hi))^2-ω^2)
  set x := √((1/(2*lo))^2-ω^2)
  set y := √((1/(2*hi))^2-ω^2)
  have hx : 77/1000 < x ∧ x < 8/100 := by
    norm_num [lo,d,δ,ω] at h₃
    constructor <;> nlinarith
  have hy : 32/1000 < y ∧ y < 34/1000 := by
    norm_num [hi,d,δ,ω] at h₄
    constructor <;> nlinarith
  unfold plusRoot minusRoot
  change 0 < 1/(2*lo)-1+x ∧ 1/(2*lo)-1+x < δ ∧ 1/(2*lo)-1-x < 0 ∧
    0 < -(1/(2*hi)-1+y) ∧ -(1/(2*hi)-1+y) < δ ∧ 6/5*δ < -(1/(2*hi)-1-y) ∧
    7/5*(1/(2*lo)-1+x) < -(1/(2*hi)-1+y)
  norm_num [lo,hi,d,ω,δ] at h₃ h₄ ⊢
  have hx' : x < 792/10000 := by nlinarith
  have hy' : y < 331/10000 := by nlinarith
  repeat' first | constructor | linarith

lemma factor (x z : ℝ) :
    U2-(1-(lo+Δ*x)-z)^2-(ω*(lo+Δ*x))^2 =
      (1+ω^2)*Δ^2*x*(1-x)+2*(1-(lo+Δ*x))*z-z^2 := by
  norm_num [U2, Δ, lo, hi, ω, δ, d]
  ring

lemma radial_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    531/1000 ≤ lo+Δ*x ∧ lo+Δ*x ≤ 534/1000 := by
  norm_num [Δ, lo, hi, ω, δ, d]
  constructor <;> linarith

theorem sigma_positive {x y : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < U2-(1-(lo+Δ*x)-δ*Δ*y)^2 := by
  obtain ⟨hl,hu⟩ := radial_bounds hx h1
  have he : 0 ≤ δ*Δ*y ∧ δ*Δ*y ≤ 1/1000 := by
    norm_num [Δ, lo, hi, ω, δ, d]
    constructor <;> linarith
  have h2 : 1/3 < U2 := by norm_num [U2,d,δ,ω]
  have hw : 0 ≤ 1-(lo+Δ*x)-δ*Δ*y := by linarith
  have hw' : 1-(lo+Δ*x)-δ*Δ*y < 1/2 := by linarith
  nlinarith

/-- The field points into the wedge at the open lower edge. -/
theorem wedge_lower {x σ : ℝ} (hx : 0 < x) (h1 : x < 1)
    (hs : 0 < σ) (he : σ^2 = U2-(1-(lo+Δ*x))^2) :
    0 < acc ω (lo+Δ*x) 0 σ := by
  have hr : 0 < lo+Δ*x := by linarith [(radial_bounds hx.le h1.le).1]
  have hδ := constants.2.2.2.1
  have hω : 0 < ω := by norm_num [ω]
  have hd : (ω*(lo+Δ*x))^2 < σ^2 := by
    have eq := factor x 0
    rw [sub_zero] at eq
    have hpos : 0 < (1+ω^2)*Δ^2*x*(1-x) := by have := sub_pos.mpr h1; positivity
    linarith
  have hσ : ω*(lo+Δ*x) < σ := by nlinarith [mul_pos hω hr]
  simpa [acc] using mul_pos hs (sub_pos.mpr ((lt_div_iff₀ hr).mpr hσ))

/-- The field points into the wedge at y = 1-x, including x = 0. -/
theorem wedge_upper {x σ : ℝ} (hx : 0 ≤ x) (h1 : x < 1)
    (hs : 0 < σ) (he : σ^2 = U2-(1-(lo+Δ*x)-δ*Δ*(1-x))^2) :
    acc ω (lo+Δ*x) (δ*Δ*(1-x)) σ + δ*(δ*Δ*(1-x)) < 0 := by
  let R := lo+Δ*x
  let z := δ*Δ*(1-x)
  have hr : 531/1000 ≤ R := (radial_bounds hx h1.le).1
  have hrp : 0 < R := by linarith
  have hz : 0 < z := mul_pos (by norm_num [Δ, lo, hi, ω, δ, d]) (sub_pos.mpr h1)
  have hb : (1+ω^2)*Δ^2*x*(1-x) ≤ 47/1000*z := by
    unfold z
    norm_num [Δ, lo, hi, ω, δ, d]
    nlinarith [sq_nonneg (1-x)]
  have hsq : σ^2 - (ω*R)^2 ≤ 985/1000*z := by
    have hf := factor x z
    change σ^2 = U2-(1-R-z)^2 at he
    change U2-(1-R-z)^2-(ω*R)^2 = _ at hf
    change _ = (1+ω^2)*Δ^2*x*(1-x)+2*(1-R)*z-z^2 at hf
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hz.le]
  have hsmall : z ≤ 1/1000 := by
    unfold z
    norm_num [Δ, lo, hi, ω, δ, d]
    linarith
  have hm : 497/1000 < ω*R := by unfold ω; linarith
  have hu : σ - ω*R < 2/1000 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ σ+ω*R by linarith)]
  have hb' : σ*(σ-ω*R) < ω*R*z := by
    have hf : 0 ≤ (σ-ω*R)^2 := sq_nonneg _
    by_cases hn : σ ≤ ω*R
    · have := mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hn)
      exact lt_of_le_of_lt this (mul_pos (by linarith : 0 < ω*R) hz)
    have hk : (σ-ω*R)^2 ≤ 2/1000*(σ-ω*R) := by nlinarith
    have hk' : (σ-ω*R) ≤ z := by
      have hh : 994/1000 < σ+ω*R := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hh.le (by linarith : 0 ≤ σ-ω*R)]
    nlinarith [mul_lt_mul_of_pos_right hm hz]
  change acc ω R z σ + δ*z < 0
  unfold acc
  have hw : δ=1-ω := by norm_num [δ,ω]
  rw [hw]
  field_simp
  linarith

end Snitch.Spiral
