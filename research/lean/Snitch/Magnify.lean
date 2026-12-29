import Snitch.Straight
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
open Set
noncomputable section
namespace Snitch.Magnify

def phi (q : ℝ) := q*Real.exp (q^2/2)

theorem dphi (q : ℝ) :
    HasDerivAt phi ((1+q^2)*Real.exp (q^2/2)) q := by
  unfold phi
  convert (hasDerivAt_id' q).fun_mul (((hasDerivAt_id' q).fun_pow 2).div_const 2).exp using 1
  ring

theorem mono : StrictMono phi := by
  apply strictMono_of_deriv_pos
  intro q
  rw [(dphi q).deriv]
  positivity

lemma phi_ge {q : ℝ} (hq : 0 ≤ q) : q ≤ phi q :=
  le_mul_of_one_le_right hq (Real.one_le_exp (by positivity))

theorem bijective : Function.Bijective phi := by
  refine ⟨mono.injective, ?_⟩
  intro x
  have hp : -|x| ≤ |x| := neg_le_self (abs_nonneg _)
  have hx : x ∈ Icc (phi (-|x|)) (phi |x|) := by
    rw [show phi (-|x|) = -phi |x| by simp [phi]]
    exact ⟨(neg_le_neg (phi_ge (abs_nonneg x))).trans (neg_abs_le x),
      (le_abs_self x).trans (phi_ge (abs_nonneg x))⟩
  have hc : Continuous phi :=
    continuous_iff_continuousAt.mpr (fun x => (dphi x).continuousAt)
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc hp hc.continuousOn hx
  exact ⟨u,hu⟩

theorem approach_equation {β u g A D : ℝ} (hb : β ≠ 0) (hd : 0 < D)
    (h : Real.log D + (β*u)^2*(D^2-1)/2 = A*(1+(β*u)^2)/(1+g)) :
    phi (β*u*D) / (β*Real.exp A) =
    u*Real.exp ((β*u)^2/2 + A*((1+(β*u)^2)/(1+g)-1)) := by
  have hsum : Real.log D + (β*u*D)^2/2 =
      (β*u)^2/2 + A*((1+(β*u)^2)/(1+g)-1) + A := by
    rw [show A*((1+(β*u)^2)/(1+g)-1) = A*(1+(β*u)^2)/(1+g)-A by ring]
    linarith
  have he := congrArg Real.exp hsum
  rw [Real.exp_add,Real.exp_log hd,Real.exp_add] at he
  unfold phi
  rw [div_eq_iff (mul_ne_zero hb (Real.exp_pos A).ne')]
  linarith [congrArg (fun z => β*u*z) he]

theorem order {f : ℝ → ℝ} {a b : ℝ}
    (hf : DifferentiableOn ℝ f (Icc a b))
    (hs : ∀ x ∈ Ioo a b, |x*deriv f x| < 1) :
    StrictMonoOn (fun x => x*Real.exp (f x)) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    (continuousOn_id.mul hf.continuousOn.rexp)
  rw [interior_Icc]
  intro x hx
  have hxd : DifferentiableAt ℝ f x := (hf x (Ioo_subset_Icc_self hx)).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)
  change 0 < deriv (fun x => x*Real.exp (f x)) x
  rw [((hasDerivAt_id' x).fun_mul hxd.hasDerivAt.exp).deriv]
  have h1 : 0 < 1+x*deriv f x := by linarith [(abs_lt.mp (hs x hx)).1]
  linarith [mul_pos h1 (Real.exp_pos (f x))]

theorem retreat_equation {D F W q g : ℝ} (hF : 0 < F) (hD : 0 < D)
    (hW : 0 < W) (hg : 0 < 1+g)
    (ht : F*D-1+q^2*Real.log (F*D) = W*F*(1+q^2)/(W*(1+g))) :
    D = (1+q^2)/(1+g) + (1-q^2*(Real.log F+Real.log D))/F ∧
    W*(1+g)*(F*D+q^2)/(1+q^2) =
      W*F+W*(1+g)-W*(1+g)*q^2/(1+q^2)*(Real.log F+Real.log D) := by
  constructor
  · rw [Real.log_mul hF.ne' hD.ne'] at ht
    field_simp at ht ⊢
    linarith
  · rw [← Real.log_mul hF.ne' hD.ne',add_comm (W*F)]
    convert Straight.retreat (sq_nonneg q) (mul_pos hW hg)
      (U := W*F/2) (W := F*D) (by rw [show 2*(W*F/2) = W*F by ring]; exact ht) using 1
    ring

end Snitch.Magnify
