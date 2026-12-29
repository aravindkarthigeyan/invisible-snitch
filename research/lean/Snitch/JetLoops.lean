import Snitch.Ordered

open Relation
namespace Snitch.Jets

/-- An outward radial hold can multiply the highest coefficient by
any factor at least one. The two orientations of a contracting loop
give equal gains with opposite translations. -/
inductive Move (g d : ℝ) : ℝ → ℝ → Prop where
  | hold (x c : ℝ) (hc : 1 ≤ c) : Move g d x (c*x)
  | add (x : ℝ) : Move g d x (g*x + d)
  | sub (x : ℝ) : Move g d x (g*x - d)

variable {g d x : ℝ}

lemma cancel_pos (hg : 0 < g) (hx : 0 < x) (h : g*x ≤ d) :
    ReflTransGen (Move g d) x 0 := by
  have hc : 1 ≤ d / (g*x) := by rw [le_div_iff₀ (by positivity), one_mul]; exact h
  have h₁ := ReflTransGen.single (Move.hold (g := g) (d := d) x _ hc)
  have h₂ := h₁.tail (Move.sub _)
  rwa [show g * (d / (g*x) * x) - d = 0 by field_simp; ring] at h₂

lemma cancel_neg (hg : 0 < g) (hx : x < 0) (h : g*(-x) ≤ d) :
    ReflTransGen (Move g d) x 0 := by
  have hc : 1 ≤ d / (g*(-x)) := by rw [le_div_iff₀ (mul_pos hg (neg_pos.mpr hx)), one_mul]; exact h
  have h₁ := ReflTransGen.single (Move.hold (g := g) (d := d) x _ hc)
  have h₂ := h₁.tail (Move.add _)
  have hn := hx.ne
  rwa [show g * (d / (g*(-x)) * x) + d = 0 by field_simp; ring] at h₂

/-- Uniformly on |x| ≤ n d only finitely many loops are needed.
The sign is chosen against the residual at each iteration. -/
theorem cancel_bounded (hg : 0 < g) (hg' : g ≤ 1) (n : ℕ) (h : |x| ≤ n*d) :
    ReflTransGen (Move g d) x 0 := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, abs_nonpos_iff] at h
    rw [h]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at h
    rcases lt_trichotomy 0 x with hx|hx|hx
    · by_cases ht : g*x ≤ d
      · exact cancel_pos hg hx ht
      rw [abs_of_pos hx] at h
      apply ReflTransGen.head (Move.sub x)
      apply ih
      rw [abs_of_pos (sub_pos.mpr (not_le.mp ht))]
      nlinarith
    · rw [← hx]
    · by_cases ht : g*(-x) ≤ d
      · exact cancel_neg hg hx ht
      rw [abs_of_neg hx] at h
      apply ReflTransGen.head (Move.add x)
      apply ih
      rw [abs_of_neg (show g*x + d < 0 by linarith)]
      nlinarith

theorem cancel (hg : 0 < g) (hg' : g ≤ 1) (hd : 0 < d) (x : ℝ) :
    ReflTransGen (Move g d) x 0 := by
  obtain ⟨n,hn⟩ := exists_nat_ge (|x|/d)
  exact cancel_bounded hg hg' n ((div_le_iff₀ hd).mp hn)

/-- The difference of two order-j coefficients evolves independently
of all matching lower coefficients and of their common forcing. -/
def coeff (j : ℕ) (s a : ℝ) := 1 - ((j:ℝ)+1)*s^2 + ((j:ℝ)-1)*a
theorem graph_coeff (j : ℕ) (s a : ℝ) :
    (1-s^2-a) - (j:ℝ)*(s^2-a) = coeff j s a := by unfold coeff; ring

theorem transverse (j : ℕ) : coeff j 1 0 = -(j:ℝ) := by unfold coeff; ring
theorem radial (j : ℕ) : coeff j 0 0 = 1 := by unfold coeff; ring

theorem homogeneous_diff {f h : ℝ → ℝ} {x c F : ℝ}
    (hf : HasDerivAt f (c * f x + F) x) (hh : HasDerivAt h (c * h x + F) x) :
    HasDerivAt (fun t => f t - h t) (c * (f x - h x)) x := by
  convert hf.sub hh using 1
  ring

theorem constant_hold (j : ℕ) (s a x : ℝ) :
    HasDerivAt (fun t => Real.exp (coeff j s a * t))
      (coeff j s a * Real.exp (coeff j s a * x)) x := by
  convert ((hasDerivAt_id' x).const_mul (coeff j s a)).exp using 1
  ring

end Snitch.Jets
