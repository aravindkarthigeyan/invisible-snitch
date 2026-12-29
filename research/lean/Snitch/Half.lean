import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
open Set
noncomputable section
namespace Snitch.Half

def numerator (B B₁ B₂ Q D : ℝ) := (-2*B+3*B₁*Q)*D-B₁*Q^2+B₂*Q^3/2

/-- The term carrying the top derivative is the drift.
Here M₁, M₂, Q₁, Q₂ are the first and second spatial derivatives. -/
theorem cancellation {w M₁ M₂ Q Q₁ Q₂ D h₁ : ℝ} (B B₁ B₂ : ℝ)
    (hw : 0 < w) (hm : w*M₁ = Q)
    (hm' : w*M₂ = Q₁ - M₁) (hq : w*Q₁ = 2*D - Q)
    (hq' : w*Q₂ = 2*(h₁ - 2*D/w)-2*Q₁) :
    B₁*M₁*Q + B*Q₁ + w*((B₂*M₁^2+B₁*M₂)*Q + 2*B₁*M₁*Q₁+B*Q₂)/2 -
      B*h₁ = numerator B B₁ B₂ Q D/w := by
  have e₁ : M₁ = Q/w := by field_simp; linarith
  have e₂ : M₂ = (Q₁-M₁)/w := by field_simp; linarith
  have e₃ : Q₁ = (2*D-Q)/w := by field_simp; linarith
  have e₄ : Q₂ = (2*(h₁-2*D/w)-2*Q₁)/w := by
    rw [eq_div_iff hw.ne',mul_comm]; exact hq'
  rw [e₄,e₂,e₁,e₃]
  unfold numerator
  field_simp
  ring

theorem numerator_bound {B B₁ B₂ Q D m E : ℝ}
    (he : 0 ≤ E) (hem : E ≤ m)
    (hB : |B| ≤ m*E) (hB₁ : |B₁| ≤ 1.01*m) (hB₂ : |B₂| ≤ 1.01)
    (hQ : |Q| ≤ E) (hD : |D| ≤ 2*E) :
    |numerator B B₁ B₂ Q D| ≤ 12*m*E^2 := by
  have hm := he.trans hem
  unfold numerator
  calc
    _ ≤ (|-2*B|+|3*B₁*Q|)*|D|+|B₁*Q^2|+|B₂*Q^3/2| := by
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
    _ ≤ (2*(m*E)+3*(1.01*m)*E)*(2*E)+(1.01*m)*E^2+1.01*E^3/2 := by
      simp only [abs_div,abs_mul,abs_pow,abs_neg]
      rw [abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num : (0:ℝ) < 3)]
      gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hem (sq_nonneg E),
      show 0 ≤ m*E^2 by positivity]

def B (a x : ℝ) := 1-Real.sqrt (1+a^2)/Real.sqrt (1+x^2)

theorem drift_bound {m a x : ℝ} (ha : |a| ≤ m) (hx : |x| ≤ m) :
    |B a x| ≤ m^2/2 ∧ |B a x| ≤ m*|x-a| := by
  have hr (r : ℝ) : 1 ≤ Real.sqrt (1+r^2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg r]
  have h1 : 0 < Real.sqrt (1+x^2) := by positivity
  have h2 : 0 < Real.sqrt (1+x^2)+Real.sqrt (1+a^2) := by positivity
  have h3 : B a x = (x^2-a^2) /
      (Real.sqrt (1+x^2)*(Real.sqrt (1+x^2)+Real.sqrt (1+a^2))) := by
    unfold B
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity),
      Real.sq_sqrt (show 0 ≤ 1+a^2 by positivity)]
  have hb : |B a x| ≤ |x^2-a^2|/2 := by
    rw [h3,abs_div,abs_of_pos (mul_pos h1 h2)]
    gcongr
    nlinarith [hr x,hr a,mul_le_mul_of_nonneg_left (hr a) h1.le]
  constructor
  · refine hb.trans ?_
    have ax : a^2 ≤ m^2 := by rw [← sq_abs]; gcongr
    have xx : x^2 ≤ m^2 := by rw [← sq_abs]; gcongr
    rw [div_le_div_iff_of_pos_right (by norm_num),abs_le]
    constructor <;> nlinarith [sq_nonneg a,sq_nonneg x]
  · refine hb.trans ?_
    rw [sq_sub_sq,abs_mul,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_right
      ((abs_add_le x a).trans (add_le_add hx ha)) (abs_nonneg (x-a))]


theorem numerator_derivative {B B₁ B₂ D M Q : ℝ → ℝ}
    {B₃ x L Q₁ : ℝ}
    (dB : HasDerivAt B (B₁ x * M x) x)
    (dB₁ : HasDerivAt B₁ (B₂ x * M x) x)
    (dB₂ : HasDerivAt B₂ (B₃ * M x) x)
    (dD : HasDerivAt D L x) (dQ : HasDerivAt Q (Q₁) x) :
    HasDerivAt (fun y => numerator (B y) (B₁ y) (B₂ y) (Q y) (D y))
      (((-2*(B₁ x*M x)+3*(B₂ x*M x)*(Q x)+3*B₁ x*(Q₁))*D x+
        (-2*B x+3*B₁ x*Q x)*L)-
        ((B₂ x*M x)*(Q x)^2+B₁ x*(2*(Q x)*(Q₁)))+
        (B₃*M x*(Q x)^3+B₂ x*(3*(Q x)^2*(Q₁)))/2) x := by
  unfold numerator
  convert ((((dB.const_mul (-2)).add ((dB₁.const_mul 3).fun_mul dQ)).fun_mul dD).sub
    (dB₁.fun_mul (dQ.fun_pow 2))).add ((dB₂.fun_mul (dQ.fun_pow 3)).div_const 2) using 1
  simp only [Pi.add_apply]
  ring

theorem bootstrap_constants {m L : ℝ} (hm : m = 0.04) (hl : L = 100) :
    0.032+108*m^3 < m ∧ (20+306*m^2*L)*1.02 < L ∧ 1/(1-m^2/2) < (1.01:ℝ) := by
  subst m L
  norm_num

/-- Conversion from the two straight-run invariants to the graph
rotated by 120 degrees, with the common scale factored out. -/
theorem landing {u h : ℝ} (hu : 0 < u) (he : 3*u^4-2*h*u^3 = 1) :
    let x := 2*(h-u)
    let y := 2/u
    x^2+y^2 = (4*u-2*h)^2 ∧
    -x/2+Real.sqrt 3*y/2 = u-h + Real.sqrt 3/u ∧
    -Real.sqrt 3*x/2-y/2 = Real.sqrt 3*(u-h)-1/u := by
  dsimp
  constructor
  · field_simp
    linarith
  constructor <;> ring

end Snitch.Half
