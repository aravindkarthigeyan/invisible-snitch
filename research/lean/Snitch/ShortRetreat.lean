import Snitch.Magnify
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
open Set Filter
open scoped Topology
noncomputable section
namespace Snitch.ShortRetreat

variable {D j : ℝ → ℝ} {q d w R u : ℝ}

lemma implicit {k : ℝ} (hD : HasDerivAt D d q) (hj : HasDerivAt j k q)
    (hp : 0 < D q) (h : ∀ᶠ x in 𝓝 q, D x - 1 + x^2*Real.log (D x) = j x*(1+x^2)) :
    d * (D q+q^2) = D q*(k*(1+q^2)+2*q*(j q-Real.log (D q))) := by
  have hs := (hasDerivAt_id' q).fun_pow 2
  have h₁ := (hD.sub_const 1).add (hs.fun_mul (hD.log hp.ne'))
  have h₂ := hj.fun_mul (hs.const_add 1)
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq h)
  norm_num at h₃
  field_simp at h₃
  linarith

/-- Formula (12.5), including the small nonconstant incoming-radius term. -/
theorem derivative {k : ℝ} (hD : HasDerivAt D d q) (hj : HasDerivAt j k q)
    (hp : 0 < D q) (h : ∀ᶠ x in 𝓝 q, D x - 1 + x^2*Real.log (D x) = j x*(1+x^2)) :
    HasDerivAt (fun x => x/Real.sqrt (D x))
      ((1+j q+q^2-q*(1+q^2)*k/2)/(Real.sqrt (D q)*(D q+q^2))) q := by
  have h₀ := h.self_of_nhds
  have h₁ := implicit hD hj hp h
  have h₂ : 2*(D q+q^2)*D q - q*d*(D q+q^2) =
      2*D q*(1+j q+q^2-q*(1+q^2)*k/2) := by
    linarith [congrArg (fun r => D q*r) h₀, congrArg (fun r => q*r) h₁]
  have hsp := Real.sqrt_pos_of_pos hp
  convert (hasDerivAt_id' q).div (hD.sqrt hp.ne') hsp.ne' using 1
  have hden : 0 < D q+q^2 := by positivity
  field_simp
  rw [Real.sq_sqrt hp.le]
  linarith

/-- The normalized derivative is positive even with a small signed
derivative of the preceding radius function. -/
lemma pos {j k : ℝ} (hd : 0 < d) (hj : 0 ≤ j) (hk : |q*k| ≤ 1) :
    0 < (1+j+q^2-q*(1+q^2)*k/2)/(Real.sqrt d*(d+q^2)) := by
  have hm := mul_le_mul_of_nonneg_right (abs_le.mp hk).2
    (show 0 ≤ 1+q^2 by positivity)
  exact div_pos (by nlinarith [sq_nonneg q]) (by positivity)

/-- The elementary part of the last width transfer. -/
lemma endpoint {z : ℝ} (hz : 0 < z) : z * Real.log (4/z) ≤ 4 := by
  have hh := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 4) hz)
  have hg := mul_le_mul_of_nonneg_left hh hz.le
  rw [mul_sub,mul_div_cancel₀ _ hz.ne'] at hg
  linarith

end Snitch.ShortRetreat
