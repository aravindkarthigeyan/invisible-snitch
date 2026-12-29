import Snitch.Straight

/-! Round 26. Exact nonlinear control coordinates and the finite pulse
formula for the variation about the undisturbed equal-speed run. -/

noncomputable section
open Real
namespace Snitch.Pulses

def r (q w : ℝ) := q*(1+w^2)
def x (q w : ℝ) := q*(1-w^2)
def y (q w : ℝ) := 2*q*w
def beta (w : ℝ) := w*exp (w^2/2)
def dq (w h : ℝ) := -h*w/(1+w^2)
def dw (q w h : ℝ) := (w+h*(w^2-1)/2)/(q*(1+w^2))

theorem radius (q w : ℝ) : x q w ^ 2 + y q w ^ 2 = r q w ^ 2 := by
  unfold x y r
  ring

lemma pos {q : ℝ} (w : ℝ) (hq : 0 < q) : 0 < r q w := by
  unfold r
  positivity

/-- Recover the pursuit equation for heading (1,h) in target-speed units. -/
theorem recover {q w h t : ℝ} {Q W : ℝ → ℝ} (hp : 0 < q)
    (hQ : Q t = q) (hW : W t = w) (dQ : HasDerivAt Q (dq w h) t)
    (dW : HasDerivAt W (dw q w h) t) :
    HasDerivAt (fun s => x (Q s) (W s)) (x q w/r q w-1) t ∧
    HasDerivAt (fun s => y (Q s) (W s)) (y q w/r q w-h) t := by
  have ha : 0 < 1+w^2 := by positivity
  constructor
  · convert dQ.fun_mul ((dW.fun_pow 2).const_sub 1) using 1
    all_goals try rfl
    simp only [hQ,hW]
    unfold x r dq dw
    norm_num
    field_simp
    ring
  · convert (dQ.const_mul 2).fun_mul dW using 1
    all_goals try rfl
    simp only [hQ,hW]
    unfold y r dq dw
    field_simp
    ring

theorem beta_equation {q w h t : ℝ} {W : ℝ → ℝ} (hp : 0 < q)
    (hW : W t = w) (dW : HasDerivAt W (dw q w h) t) :
    HasDerivAt (fun s => beta (W s))
      (beta w / q + h * exp (w^2/2) * (w^2-1)/(2*q)) t := by
  have ha : 0 < 1+w^2 := by positivity
  convert dW.fun_mul (((dW.fun_pow 2).div_const 2).exp) using 1
  all_goals try rfl
  simp only [hW]
  unfold beta dw
  norm_num
  field_simp

theorem beta_increasing : StrictMono beta := by
  apply strictMono_of_deriv_pos
  intro x
  have h := (hasDerivAt_id' x).fun_mul
    ((((hasDerivAt_id' x).fun_pow 2).div_const 2).exp)
  change 0 < deriv (fun s => s*exp (s^2/2)) x
  rw [h.deriv]
  norm_num
  nlinarith [exp_pos (x^2/2),mul_nonneg (sq_nonneg x) (exp_pos (x^2/2)).le]

/-- A unit-duration constant input for the linearized equation. -/
lemma linear_step (q a h t : ℝ) :
    HasDerivAt (fun s => (a-h/2)*exp (s/q)+h/2)
      ((((a-h/2)*exp (t/q)+h/2)-h/2)/q) t := by
  convert (((hasDerivAt_id' t).div_const q).exp.const_mul (a-h/2)).add_const (h/2)
    using 1
  simp
  ring

/-- The discounted state after n pulses is a polynomial in z = exp(-1/q). -/
lemma pulse_sum (z : ℝ) (a h : ℕ → ℝ)
    (hs : ∀ i, z*a (i+1) = a i - (1-z)*h i/2) (n : ℕ) :
    z^n*a n = a 0 - (1-z)/2 * ∑ i ∈ Finset.range n, h i*z^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ,mul_assoc,hs]
    linarith [ih]

theorem admissible {p h : ℝ} (hp : 2 ≤ p) (hh : |h| ≤ 1/p) :
    (1-1/p)^2*(1+h^2) ≤ 1 := by
  have hx : 0 < p := by linarith
  have hu : 0 < 1/p := by positivity
  have hl : 1/p ≤ 1 := (div_le_iff₀ hx).mpr (by linarith)
  have he : h^2 ≤ (1/p)^2 := sq_le_sq.mpr (by rwa [abs_of_pos hu])
  have hv : (1-1/p)^2 ≤ 1-1/p := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (1-1/p)),
    mul_le_mul_of_nonneg_right hv (sq_nonneg (1/p)),pow_nonneg hu.le 3]

end Snitch.Pulses
