import Snitch.Straight
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Straight-run amplification, grazing and cancellation for real speeds.
Lengths and times are in units of the initial radius. -/

open Real
noncomputable section
namespace Snitch.Cancellation

variable {a b n z : ℝ}

/-- A target reaching radius a has small initial squared half-angle sine b. -/
theorem close_width (hn : 0 < n) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1) (h : (1-b)*z + b*z^(-n) ≤ a) :
    b ≤ a^(n+1) := by
  have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz hz' (neg_nonpos.mpr hn.le)
  have hza : z ≤ a := by nlinarith [mul_le_mul_of_nonneg_left (hz'.trans hp) hb]
  have hab : b * z ^ (-n) ≤ a := by nlinarith
  rw [Real.rpow_neg hz.le, ← div_eq_mul_inv] at hab
  have hpos := Real.rpow_pos_of_pos hz n
  calc
    b ≤ a*z^n := (div_le_iff₀ hpos).mp hab
    _ ≤ a*a^n := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.le hza hn.le)
      (hz.le.trans hza)
    _ = a^(n+1) := by rw [Real.rpow_add_one (hz.trans_le hza).ne', mul_comm]

theorem half_radius {P b z : ℝ} (hP : 1 < P)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hz : 0 < z) (hz' : z ≤ 1)
    (h : (1-b)*z + b*z^(-(2*P-1)) ≤ 1/2) :
    √b ≤ (2:ℝ)^(-P) := by
  have he := close_width (by linarith : 0 < 2*P-1) hb hb' hz hz' h
  rw [sub_add_cancel, one_div, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    show -(2*P) = -P + -P by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2), ← sq] at he
  exact Real.sqrt_le_iff.mpr ⟨by positivity, he⟩

theorem invariant (hb : b ≤ 1) (hz : 0 < z) (n : ℝ) :
    ((1-b)*z)^n * (b*z^(-n)) = (1-b)^n * b := by
  rw [Real.mul_rpow (sub_nonneg.mpr hb) hz.le, Real.rpow_neg hz.le]
  have hpos := Real.rpow_pos_of_pos hz n
  field_simp

/-- Exact invariant at a grazing contact, with arbitrary real n = 2P-1. -/
theorem grazing_equation (hn : 0 < n) (hb : b ≤ 1) (hz : 0 < z)
    (ht : (1-b)*z = n*(b*z^(-n))) (hr : (1-b)*z + b*z^(-n) = a) :
    (1-b)^n*b = (n/(n+1))^n * (a^(n+1)/(n+1)) := by
  have hN : 0 < n+1 := by positivity
  have hB : b*z^(-n) = a/(n+1) := by apply (eq_div_iff hN.ne').mpr; linarith
  have hA : (1-b)*z = n/(n+1)*a := by rw [ht,hB]; ring
  have ha : 0 ≤ a := by
    have hA' := mul_nonneg (sub_nonneg.mpr hb) hz.le
    have hB' : 0 ≤ b*z^(-n) := nonneg_of_mul_nonneg_right (ht ▸ hA') hn
    linarith
  rw [← invariant hb hz n, hA, hB, Real.mul_rpow (by positivity) ha,
    Real.rpow_add_of_nonneg ha hn.le (by norm_num : (0:ℝ) ≤ 1), Real.rpow_one]
  ring

lemma coeff_lower (hn : 0 < n) :
    (Real.exp 1)⁻¹ ≤ (n/(n+1))^n := by
  have hN : 0 < n+1 := by positivity
  rw [← Real.exp_neg, Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
  have hh := Real.log_le_sub_one_of_pos (div_pos hN hn)
  rw [show (n+1)/n = (n/(n+1))⁻¹ by rw [inv_div], Real.log_inv, inv_div] at hh
  have he : ((n+1)/n - 1)*n = 1 := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_right hh hn.le]

theorem grazing_width (hn : 0 < n) (ha : 0 < a) (hb : 0 ≤ b)
    (hb' : b ≤ 1/(n+1))
    (he : (1-b)^n*b = (n/(n+1))^n * (a^(n+1)/(n+1))) :
    a^(n+1)/(Real.exp 1 * (n+1)) ≤ b ∧ b ≤ a^(n+1)/(n+1) := by
  have hN : 0 < n+1 := by positivity
  have hnb : n/(n+1) ≤ 1-b := by
    have : n/(n+1) + 1/(n+1) = 1 := by field_simp
    linarith
  have hp : 0 < n/(n+1) := by positivity
  have hp' := hp.trans_le hnb
  constructor
  · calc
      a^(n+1)/(Real.exp 1 * (n+1)) = (Real.exp 1)⁻¹ * (a^(n+1)/(n+1)) := by field_simp
      _ ≤ (n/(n+1))^n * (a^(n+1)/(n+1)) :=
        mul_le_mul_of_nonneg_right (coeff_lower hn) (by positivity)
      _ = (1-b)^n*b := he.symm
      _ ≤ 1^n*b :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp'.le (by linarith) hn.le) hb
      _ = b := by rw [Real.one_rpow, one_mul]
  · apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hp n)).mp
    rw [← he]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hnb hn.le) hb

/-- Monotonicity of the straight clock in the initial label. -/
lemma clock_slope (hn : 0 < n) (hz : 0 < z) :
    0 ≤ z^(-n) + n*z - (n+1) := by
  rw [Real.rpow_def_of_pos hz]
  linarith [Real.add_one_le_exp (Real.log z * (-n)),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz) hn.le]

def clock (n b z : ℝ) := n*(1-b)*z - b*z^(-n) + (n+1)*b

theorem z_order {c w : ℝ} (hn : 0 < n) (hbc : b ≤ c)
    (hc : 0 ≤ c) (hc' : c < 1) (hz : 0 < z) (hw : 0 < w)
    (he : clock n b z = clock n c w) : z ≤ w := by
  by_contra! h
  have hpow : z^(-n) ≤ w^(-n) := by
    rw [Real.rpow_neg hz.le, Real.rpow_neg hw.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw n) (Real.rpow_le_rpow hw.le h.le hn.le)
  unfold clock at he
  linarith [mul_nonneg (sub_nonneg.mpr hbc) (clock_slope hn hz),
    mul_lt_mul_of_pos_left h (mul_pos hn (sub_pos.mpr hc')),
    mul_le_mul_of_nonneg_left hpow hc]

theorem radial_order {c w : ℝ} (hn : 0 < n) (hbc : b ≤ c)
    (hc : 0 ≤ c) (hc' : c < 1) (hz : 0 < z) (hz' : z ≤ 1) (hw : 0 < w)
    (he : clock n b z = clock n c w) :
    (1-b)*z + b*z^(-n) ≤ (1-c)*w + c*w^(-n) := by
  have hzw := z_order hn hbc hc hc' hz hw he
  have h : (1-b)*z + b ≤ (1-c)*w + c := by
    nlinarith [mul_le_mul_of_nonneg_left hzw (sub_nonneg.mpr hc'.le),
      mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hbc)]
  unfold clock at he
  linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ n+1)]

/-- Order of the squared half-angle tangent at fixed time. The proof splits
at the sign of B - n A, using its ratio to A on one side and B on the other. -/
theorem bearing_order {c w δ : ℝ} (hn : 0 < n) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : c < 1) (hz : 0 < z) (hw : 0 < w)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (he : clock n b z = n*δ) (he' : clock n c w = n*δ) :
    b*z^(-n) / ((1-b)*z) ≤ c*w^(-n) / ((1-c)*w) := by
  have hc0 := hb.trans hbc
  have hzw := z_order hn hbc hc0 hc hz hw (he.trans he'.symm)
  rw [div_le_div_iff₀ (mul_pos (sub_pos.mpr (hbc.trans_lt hc)) hz)
    (mul_pos (sub_pos.mpr hc) hw)]
  unfold clock at he he'
  have hD : b*z^(-n) - n*((1-b)*z) = (n+1)*b - n*δ := by linarith
  have hD' : c*w^(-n) - n*((1-c)*w) = (n+1)*c - n*δ := by linarith
  rcases le_total ((n+1)*b - n*δ) 0 with h | h
  · have hs : ((n+1)*b-n*δ)*(1-c) ≤ ((n+1)*c-n*δ)*(1-b) := by
      linarith [mul_nonneg (sub_nonneg.mpr hbc)
        (by nlinarith : 0 ≤ n+1-n*δ)]
    have h1 := mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_left hzw (sub_nonneg.mpr hc.le)) h
    have h2 := mul_le_mul_of_nonneg_right hs hz.le
    rw [← hD] at h1 h2
    rw [← hD'] at h2
    linarith
  · have hs : ((n+1)*b-n*δ)*c ≤ ((n+1)*c-n*δ)*b := by
      linarith [mul_nonneg (sub_nonneg.mpr hbc) (mul_nonneg hn.le hd)]
    have hp : w^(-n) ≤ z^(-n) := by
      rw [Real.rpow_neg hw.le, Real.rpow_neg hz.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hz n) (Real.rpow_le_rpow hz.le hzw hn.le)
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hc0) h
    have h2 := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hz.le (-n))
    rw [← hD] at h1 h2
    rw [← hD'] at h2
    apply (mul_le_mul_iff_right₀ hn).mp
    linarith

def point (r θ : ℝ) := (r : ℂ) * Complex.exp (Complex.I * θ)

lemma turn_chord {x y : ℝ} (h : x ≤ y) :
    ‖Complex.exp (Complex.I * y) - Complex.exp (Complex.I * x)‖ ≤ y-x := by
  have hh : ‖Complex.exp (Complex.I * x)‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hsplit : Complex.exp (Complex.I * y) - Complex.exp (Complex.I * x) =
      Complex.exp (Complex.I * x) * (Complex.exp (Complex.I * ((y-x : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one, Complex.ofReal_sub, ← mul_add,
      add_sub_cancel]
  rw [hsplit, norm_mul, hh, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := y-x)).trans_eq
    ((Real.norm_eq_abs _).trans (abs_of_nonneg (sub_nonneg.mpr h)))

lemma polar_chord {r R x y M : ℝ} (hr : 0 ≤ r) (h : r ≤ R) (hM : R ≤ M)
    (hx : x ≤ y) : ‖point R y - point r x‖ ≤ R-r + M*(y-x) := by
  have he : point R y - point r y =
      ((R-r : ℝ) : ℂ) * Complex.exp (Complex.I * y) := by
    rw [Complex.ofReal_sub, sub_mul]; rfl
  have he' : point r y - point r x =
      (r : ℂ) * (Complex.exp (Complex.I * y) - Complex.exp (Complex.I * x)) := by
    rw [mul_sub]; rfl
  refine (norm_sub_le_norm_sub_add_norm_sub (point R y) (point r y) (point r x)).trans ?_
  rw [he, he', norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg hr,
    mul_comm Complex.I (y : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [mul_comm (y : ℂ) Complex.I]
  exact add_le_add le_rfl (mul_le_mul (h.trans hM) (turn_chord hx)
    (norm_nonneg _) (hr.trans (h.trans hM)))

/-- Uniform upper bound for every inscribed polygon, so refining an angular
partition cannot introduce a hidden factor from transverse amplification. -/
theorem polar_partition {r θ : ℕ → ℝ} {M : ℝ} (k : ℕ)
    (hr : ∀ i, 0 ≤ r i) (hm : ∀ i, r i ≤ M)
    (h : Monotone r) (ht : Monotone θ) :
    ∑ i ∈ Finset.range k, ‖point (r (i+1)) (θ (i+1)) - point (r i) (θ i)‖ ≤
      r k - r 0 + M*(θ k - θ 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [polar_chord (hr k) (h (Nat.le_succ k)) (hm (k+1)) (ht (Nat.le_succ k))]

end Snitch.Cancellation
