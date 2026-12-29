import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Set
open scoped Real

namespace Snitch.Straight
noncomputable section

def x (a b : ℝ) := a^2-b^2
def y (a b : ℝ) := 2*a*b
def r (a b : ℝ) := a^2+b^2

theorem radius (a b : ℝ) : (x a b)^2 + (y a b)^2 = (r a b)^2 := by
  unfold x y r
  ring

/-- The square-root equations imply the relative pursuit equation under
the physical clock with derivative 2r. Here V is the target speed and u
is the signed speed along the first coordinate. -/
theorem chart {V u s a b : ℝ} {A B : ℝ → ℝ} (ha : A s = a) (hb : B s = b)
    (da : HasDerivAt A ((V-u)*a) s) (db : HasDerivAt B ((V+u)*b) s)
    (hr : 0 < r a b) :
    HasDerivAt (fun z => x (A z) (B z)) ((V * x a b / r a b - u) * (2*r a b)) s ∧
    HasDerivAt (fun z => y (A z) (B z)) ((V * y a b / r a b) * (2*r a b)) s := by
  constructor
  · convert (da.fun_pow 2).sub (db.fun_pow 2) using 1
    all_goals try rfl
    simp only [ha,hb]
    field_simp
    unfold x r
    norm_num
    ring
  · convert (da.const_mul 2).fun_mul db using 1
    all_goals try rfl
    simp only [ha,hb]
    field_simp
    unfold y
    ring

theorem exponential_solution (V u a b s : ℝ) :
    HasDerivAt (fun z => a * Real.exp ((V-u)*z)) ((V-u)*(a*Real.exp ((V-u)*s))) s ∧
    HasDerivAt (fun z => b * Real.exp ((V+u)*z)) ((V+u)*(b*Real.exp ((V+u)*s))) s := by
  constructor
  · convert (((hasDerivAt_id' s).const_mul (V-u)).exp.const_mul a) using 1
    ring
  · convert (((hasDerivAt_id' s).const_mul (V+u)).exp.const_mul b) using 1
    ring

/-- Algebraic invariance of (x + V*r) up to a translation in physical time. -/
theorem axial {a b A B V t : ℝ}
    (h : (1-V^2)*t = (1+V)*(a^2-A^2) + (1-V)*(B^2-b^2)) :
    x A B + V*r A B = x a b + V*r a b - (1-V^2)*t := by
  rw [h]
  unfold x r
  ring

/-- Radius identity in the equal-speed retreat. q is the squared
half-angle tangent measured from the direction opposite to travel. -/
theorem retreat {P q W U : ℝ} (hq : 0 ≤ q) (hp : 0 < P)
    (ht : W - 1 + q*Real.log W = 2*U*(1+q)/P) :
    P*(W+q)/(1+q) = P+2*U - P*q/(1+q)*Real.log W := by
  have hq' : 0 < 1+q := by positivity
  field_simp at ht ⊢
  linarith

/-- Scalar radius formula in the closed first-stop chart. zpow = z^(2p-1),
t2 is the squared half-angle tangent from the reversed axis. -/
theorem front {p z zpow t2 : ℝ} (hp : 2 ≤ p) (ht : (2*p-1)*t2+2*p*zpow = 1)
    (hd : 0 < t2 + z * zpow) :
    z*(1+t2)/(t2 + z*zpow) = 2*p*z*(1-zpow)/(1-2*p*zpow+(2*p-1)*z*zpow) := by
  have hm : 0 < 2*p - 1 := by linarith
  have den : 1-2*p*zpow+(2*p-1)*z*zpow = (2*p-1)*(t2+z*zpow) := by linarith
  rw [den]
  field_simp
  linarith [congrArg (fun a => z*a) ht]

/-- The noncircular landing equation, written without any fractional powers. -/
theorem landing_equation {n k lam T2 X : ℝ} (hl : 0 < lam) (hn : 0 < n)
    (h : 1-lam + (k*lam - T2)/n = (1+T2)*(1+X)) :
    k = n + (n+1)*T2/lam + n*(1+T2)*X/lam := by
  field_simp at h ⊢
  linarith

end
end Snitch.Straight
