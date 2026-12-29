import Snitch.Beta
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-! Round 30. A derivative array is indexed from zero. L already includes
division by p!, so the integrand has no remaining factorial. The argument
allows arbitrary derivative arrays on a closed interval with derivatives
only taken in its interior. -/
noncomputable section
namespace Snitch.Moments
open Set MeasureTheory Polynomial

abbrev Jet := ℕ → ℝ → ℝ
def tailJ (P : Jet) : Jet := fun n => P (n+1)

def edge : ℕ → Jet → Jet → ℝ → ℝ
  | 0, _, _, _ => 0
  | p+1, P, L, x => P 0 x * L p x - edge p (tailJ P) L x

def Derivatives (P : Jet) (p : ℕ) (x : ℝ) : Prop :=
  ∀ k < p, HasDerivAt (P k) (P (k+1) x) x

lemma d_edge {P L : Jet} {p : ℕ} {x : ℝ}
    (hp : Derivatives P p x) (hl : Derivatives L p x) :
    HasDerivAt (edge p P L)
      (P 0 x * L p x - (-1:ℝ)^p * P p x * L 0 x) x := by
  induction p generalizing P with
  | zero =>
    simpa [edge] using (hasDerivAt_const x (0:ℝ))
  | succ p ih =>
    have ht := ih (P := tailJ P) (fun k hk => hp (k+1) (Nat.succ_lt_succ hk))
      (fun k hk => hl k (Nat.lt_succ_of_lt hk))
    have hf := ((hp 0 (by omega)).fun_mul (hl p (by omega))).fun_sub ht
    convert hf using 1
    · rfl
    simp only [tailJ,pow_succ]
    ring

lemma cont_edge {P L : Jet} {p : ℕ} {I : Set ℝ}
    (hp : ∀ k ≤ p, ContinuousOn (P k) I)
    (hl : ∀ k ≤ p, ContinuousOn (L k) I) :
    ContinuousOn (edge p P L) I := by
  induction p generalizing P with
  | zero => exact continuousOn_const
  | succ p ih =>
    exact ((hp 0 (by omega)).mul (hl p (by omega))).sub
      (ih (P := tailJ P) (fun k hk => hp (k+1) (by omega))
        (fun k hk => hl k (by omega)))

theorem boundary_transfer {P L : Jet} {p : ℕ} {a b : ℝ} (hab : a ≤ b)
    (cp : ∀ k ≤ p, ContinuousOn (P k) (Icc a b))
    (cl : ∀ k ≤ p, ContinuousOn (L k) (Icc a b))
    (hp : ∀ x ∈ Ioo a b, Derivatives P p x)
    (hl : ∀ x ∈ Ioo a b, Derivatives L p x)
    (hz : ∀ x ∈ Ioo a b, P p x = 0) :
    (∫ t in a..b, P 0 t * L p t) = edge p P L b - edge p P L a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (cont_edge cp cl) ?_ (((cp 0 (Nat.zero_le p)).mul (cl p le_rfl)).intervalIntegrable_of_Icc hab)
  intro x hx
  simpa [hz x hx] using d_edge (hp x hx) (hl x hx)

/-- If the input has its first p-1 derivatives zero at the left endpoint,
all polynomial moments of the transform are determined by the right edge. -/
theorem prescribed {P L : Jet} {p : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (cp : ∀ k ≤ p, ContinuousOn (P k) (Icc 0 a))
    (cl : ∀ k ≤ p, ContinuousOn (L k) (Icc 0 a))
    (hp : ∀ x ∈ Ioo 0 a, Derivatives P p x)
    (hl : ∀ x ∈ Ioo 0 a, Derivatives L p x)
    (hz : ∀ x ∈ Ioo 0 a, P p x = 0)
    (h0 : ∀ k < p, L k 0 = 0) :
    (∫ t in (0:ℝ)..a, P 0 t * L p t) = edge p P L a := by
  rw [boundary_transfer ha cp cl hp hl hz]
  suffices he : ∀ n ≤ p, ∀ Q, edge n Q L 0 = 0 by rw [he p le_rfl,sub_zero]
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro hn Q
    rw [edge,h0 _ (by omega),ih (by omega),mul_zero,sub_zero]

section Gram
variable {p : ℕ}

def graph (v : Fin p → ℝ) (x : ℝ) := ∑ i, v i * x ^ (i : ℕ)

lemma cg (v : Fin p → ℝ) : Continuous (graph v) := by
  unfold graph
  fun_prop

lemma all_zero (v : Fin p → ℝ) (h : ∀ x ∈ Ioo (0:ℝ) 1, graph v x = 0) :
    v = 0 := by
  let P : Polynomial ℝ := ∑ i, C (v i) * X ^ (i : ℕ)
  have hz : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite (by norm_num : (0:ℝ) < 1)).mono ?_
    intro x hx
    change eval x P = eval x 0
    simpa [P, Polynomial.eval_finsetSum,graph] using h x hx
  funext i
  have ho := congrArg (fun f : Polynomial ℝ => f.coeff (i:ℕ)) hz
  simp only [P,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero,Fin.val_inj] at ho
  simpa using ho

def wt (x : ℝ) := (1-x)^4

def mom (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun v i := ∫ t in (0:ℝ)..1, t^(i:ℕ)*wt t*graph v t
  map_add' := by
    intro v w
    funext i
    simp only [Pi.add_apply]
    rw [← intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; unfold wt graph; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold wt graph; fun_prop)]
    apply intervalIntegral.integral_congr
    intro x _
    simp [graph,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' := by
    intro c v
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [graph,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring

theorem positive {v : Fin p → ℝ} (hv : v ≠ 0) :
    0 < ∑ i, v i * mom p v i := by
  have hx : ∃ x ∈ Ioo (0:ℝ) 1, graph v x ≠ 0 := by
    by_contra! h
    exact hv (all_zero v h)
  obtain ⟨x,hx,hx'⟩ := hx
  have hc : Continuous (fun x => wt x * graph v x ^ 2) := by
    unfold wt graph
    fun_prop
  have hpos : 0 < ∫ t in (0:ℝ)..1, wt t * graph v t ^ 2 := by
    apply intervalIntegral.integral_pos zero_lt_one hc.continuousOn
    · intro y _
      unfold wt
      positivity
    · refine ⟨x,⟨hx.1.le,hx.2.le⟩,?_⟩
      exact mul_pos (pow_pos (sub_pos.mpr hx.2) _) (sq_pos_of_ne_zero hx')
  have he : (∑ i, v i * mom p v i) =
      ∫ t in (0:ℝ)..1, wt t * graph v t ^ 2 := by
    change (∑ i, v i * ∫ t in (0:ℝ)..1, t^(i:ℕ)*wt t*graph v t) = _
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun i _ => by
      apply Continuous.intervalIntegrable; unfold wt graph; fun_prop)]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [← mul_assoc,← Finset.sum_mul]
    change graph v y * wt y * graph v y = _
    ring
  rwa [he]

/-- Existence of the fourth-order vanishing polynomial correction with
an arbitrary prescribed list of moments. -/
theorem match_moments (b : Fin p → ℝ) :
    ∃ v : Fin p → ℝ, ∀ i : Fin p,
      (∫ t in (0:ℝ)..1, t^(i:ℕ)*(1-t)^4*graph v t) = b i := by
  have hinj : Function.Injective (mom p) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra h
    simpa [hv] using positive h
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hinj b
  exact ⟨v,fun i => congrFun hv i⟩
end Gram
end Snitch.Moments
