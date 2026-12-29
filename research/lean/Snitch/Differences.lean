import Snitch.Transform
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.GCongr

/-! Round 28. The top spatial derivative in the new nonlinear sweep.
The functions A i are the reversed sequence of coefficient differences,
starting with L (p-1). Use A p = A (p-1). X i is the average of the
third derivative with the corresponding weight. -/

open Finset
noncomputable section
namespace Snitch.Differences

def weight (p : ℕ) (b : ℕ → ℝ) (j : ℕ) :=
  ((p:ℝ)+1)*b (j+1)-(p:ℝ)*b j

lemma weight_bound {p : ℕ} (hp : 0 < p) {b : ℕ → ℝ} {j : ℕ} {M : ℝ}
    (h : |b (j+1)| ≤ M/p)
    (h' : |b (j+1)-b j| ≤ M/(p:ℝ)^2) :
    |weight p b j| ≤ 2*M/p := by
  have hp' : (0:ℝ) < p := by positivity
  unfold weight
  rw [show ((p:ℝ)+1)*b (j+1)-(p:ℝ)*b j =
    b (j+1)+(p:ℝ)*(b (j+1)-b j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hp']
  calc
    _ ≤ M/p + (p:ℝ)*(M/(p:ℝ)^2) :=
      add_le_add h (mul_le_mul_of_nonneg_left h' hp'.le)
    _ = _ := by field_simp; ring

lemma weight_difference {p : ℕ} (hp : 0 < p) {b : ℕ → ℝ} {j : ℕ} {M : ℝ}
    (h : |b (j+2)-b (j+1)| ≤ M/(p:ℝ)^2)
    (h' : |b (j+2)-2*b (j+1)+b j| ≤ M/(p:ℝ)^3) :
    |weight p b (j+1)-weight p b j| ≤ 2*M/(p:ℝ)^2 := by
  have hp' : (0:ℝ) < p := by positivity
  have he : weight p b (j+1)-weight p b j =
      (b (j+2)-b (j+1))+(p:ℝ)*(b (j+2)-2*b (j+1)+b j) := by
    unfold weight
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hp']
  calc
    _ ≤ M/(p:ℝ)^2 + (p:ℝ)*(M/(p:ℝ)^3) :=
      add_le_add h (mul_le_mul_of_nonneg_left h' hp'.le)
    _ = _ := by field_simp; ring

lemma by_parts (n : ℕ) (A X : ℕ → ℝ) :
    (∑ i ∈ range n, A i*(X (i+1)-X i)) =
      A n*X n - A 0*X 0 -
      ∑ i ∈ range n, (A (i+1)-A i)*X (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

/-- Crucially the exceptional weight at index p need only be bounded by 6 M.
The average X 0, unlike an arbitrary input vector, is small. -/
theorem top_derivative {p : ℕ} (hp : 0 < p)
    {A X : ℕ → ℝ} {B M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hB : |B| ≤ 6*M)
    (hA : ∀ i ≤ p, |A i| ≤ 2*M/p)
    (hD : ∀ i < p, |A (i+1)-A i| ≤ 2*M/(p:ℝ)^2)
    (hX : ∀ i ≤ p, |X i| ≤ T)
    (h₀ : |X 0| ≤ T/p) :
    |B*X 0 + ∑ i ∈ range p, A i*(X (i+1)-X i)| ≤ 12*M*T/p := by
  have hp' : (0:ℝ) < p := by positivity
  have hh : |∑ i ∈ range p, (A (i+1)-A i)*X (i+1)| ≤ 2*M*T/p := by
    calc
      _ ≤ ∑ i ∈ range p, |(A (i+1)-A i)*X (i+1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range p, 2*M/(p:ℝ)^2*T := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul]
        exact mul_le_mul (hD i (mem_range.mp hi)) (hX _ (mem_range.mp hi))
          (abs_nonneg _) (by positivity)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp
  rw [by_parts]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (show |B*X 0| ≤ 6*M*(T/p) by
    rw [abs_mul]; exact mul_le_mul hB h₀ (abs_nonneg _) (by positivity)) ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add
      (show |A p*X p| ≤ 2*M/p*T by rw [abs_mul]; gcongr; exact hA p le_rfl; exact hX p le_rfl)
      (show |A 0*X 0| ≤ 2*M/p*T by
        rw [abs_mul]; exact mul_le_mul (hA 0 (Nat.zero_le _)) (hX 0 (Nat.zero_le _))
          (abs_nonneg _) (by positivity)))) hh))).trans ?_
  exact le_of_eq (by ring)

/-- Local rule for successive coefficients of M(w/(1-z)).
E = w d/dw and E Cⱼ = (j+1)(Cⱼ₊₁-Cⱼ). -/
theorem coefficient_step (j : ℕ) {l m n El Em : ℝ}
    (hl : El = (j:ℝ)*(m-l))
    (hm : Em = ((j:ℝ)+1)*(n-m)) :
    (Em-El)+(j:ℝ)*(m-l) = ((j:ℝ)+1)*(n-m) := by linarith

/-- In the last coefficient the missing contribution is exactly the
transport term, independent of the lower coefficients. -/
theorem transport (p : ℕ) (B w h' u t : ℝ) :
    ((p:ℝ)+1)*(t+B*(w*h'/((p:ℝ)+1)))-(p:ℝ)*u-B*w*h' =
      ((p:ℝ)+1)*t-(p:ℝ)*u := by
  field_simp
  ring

end Snitch.Differences
