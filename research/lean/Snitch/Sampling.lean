import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite grids. The ODE bounds, the circle covering argument and G1
are paper inputs. Here we check the short-arc distortion, the payment
for missing gaps, and the passage to the quadratic threshold. -/
namespace Snitch.Sampling

theorem short_arc {K h D δ arc : ℝ}
    (k0 : 0 ≤ K) (d0 : 0 ≤ D) (h0 : 0 ≤ h) (hd : h ≤ 2*D)
    (ds : D ≤ δ) (kd : K*δ ≤ 3/125)
    (err : arc ≤ D + K*h^2) : arc ≤ 11/10*D := by
  have hsq : h^2 ≤ 4*D^2 := by nlinarith
  have kd' : K*D ≤ 3/125 := (mul_le_mul_of_nonneg_left ds k0).trans kd
  nlinarith [mul_le_mul_of_nonneg_left hsq k0, mul_le_mul_of_nonneg_right kd' d0]

theorem gap_cost {L Z m δ g : ℝ}
    (m0 : 0 ≤ m) (small : δ ≤ 1) (gsmall : g ≤ δ/10)
    (long : m*δ ≤ Z)
    (cover : L ≤ 11/10*Z + (m+1)*g) :
    L ≤ 6/5*Z + 1/10 := by
  have h := mul_le_mul_of_nonneg_left gsmall (show 0 ≤ m+1 by linarith)
  linarith

theorem deadline {P v t T L Z : ℝ}
    (p0 : 0 < P) (speed : P*(1-v) = 1)
    (growth : 6 + 2*v*t ≤ L) (length : L ≤ 6/5*Z + 1/10)
    (time : Z ≤ (1-v)*(T-t)) :
    t + P*(4 + 5/3*v*t) ≤ T := by
  have h : 4 + 5/3*v*t ≤ (1-v)*(T-t) := by linarith
  have h' := mul_le_mul_of_nonneg_left h p0.le
  rw [← mul_assoc, speed, one_mul] at h'
  linarith

theorem quadratic {P v T : ℝ}
    (p0 : 0 < P) (speed : P*(1-v) = 1)
    (bound : 3*P/4 + P*(4 + 5/3*v*(3*P/4)) ≤ T) :
    P^2 < T := by
  have hs := congrArg (fun x : ℝ => x * P) speed
  nlinarith [sq_nonneg P]

end Snitch.Sampling
