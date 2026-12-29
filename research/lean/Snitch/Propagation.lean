import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open Set Metric Complex
open Complex.HadamardThreeLines

noncomputable section
namespace Snitch.Propagation

variable {A : ℝ} {f : ℂ → ℂ} {z : ℂ}

def upper : Set ℂ := closedBall 0 1 ∩ {w | 0 ≤ w.im}

def barrier (z : ℂ) : ℂ := 1 + 2 * I * z - z^2

lemma barrier_re (z : ℂ) : (barrier z).re = 1 - 2*z.im - z.re^2 + z.im^2 := by
  simp [barrier, pow_two]
  ring

lemma upper_closed : IsClosed upper :=
  isClosed_closedBall.inter (isClosed_le continuous_const continuous_im)

lemma barrier_top (hz : ‖z‖ = 1) (hi : 0 ≤ z.im) : (barrier z).re ≤ 0 := by
  rw [barrier_re]
  have hs := normSq_eq_norm_sq z
  rw [normSq_apply, hz] at hs
  have h := (le_abs_self z.im).trans (abs_im_le_norm z)
  rw [hz] at h
  nlinarith

lemma barrier_mid (hz : ‖z‖ ≤ 1/8) : 1/2 ≤ (barrier z).re := by
  rw [barrier_re]
  have hi := (le_abs_self z.im).trans ((abs_im_le_norm z).trans hz)
  obtain ⟨hl,hr⟩ := abs_le.mp ((abs_re_le_norm z).trans hz)
  nlinarith [sq_nonneg z.im]

/-- A diameter of small values controls a smaller half-disc, by the
maximum principle applied after multiplication by an entire weight. -/
theorem upper_bound (ha : 0 ≤ A)
    (hd : DifferentiableOn ℂ f (closedBall 0 1))
    (hb : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ 1)
    (hsm : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ Real.exp (-A))
    (hz : ‖z‖ ≤ 1/8) (hi : 0 ≤ z.im) : ‖f z‖ ≤ Real.exp (-A/2) := by
  let G := fun w => f w * Complex.exp (A * barrier w)
  have dg : DifferentiableOn ℂ G (closure upper) := by
    rw [upper_closed.closure_eq]
    apply (hd.mono inter_subset_left).mul
    unfold barrier
    fun_prop
  have hbnd : Bornology.IsBounded upper :=
    (isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset inter_subset_left
  have gm : ∀ w, ‖G w‖ = ‖f w‖ * Real.exp (A * (barrier w).re) := by
    intro w
    simp [G,norm_exp]
  have hfront : ∀ w ∈ frontier upper, ‖G w‖ ≤ 1 := by
    intro w hw
    have hw' := upper_closed.frontier_subset hw
    have hn : ‖w‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using hw'.1
    have hy : 0 ≤ w.im := hw'.2
    rw [gm]
    rcases hn.eq_or_lt with he|he
    · exact (mul_le_of_le_one_right (norm_nonneg (f w))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha (barrier_top he hy)))).trans
        (hb w hn)
    have hwi : w.im = 0 := by
      by_contra hne
      have hpos : 0 < w.im := lt_of_le_of_ne hy (Ne.symm hne)
      have hop : IsOpen (ball (0:ℂ) 1 ∩ {w : ℂ | 0 < w.im}) :=
        isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
      have hsub : ball (0:ℂ) 1 ∩ {w : ℂ | 0 < w.im} ⊆ upper := by
        intro u hu
        exact ⟨ball_subset_closedBall hu.1, (show 0 < u.im from hu.2).le⟩
      exact hw.2 (interior_maximal hsub hop ⟨by simpa [mem_ball] using he,hpos⟩)
    have hs : ‖f w‖ ≤ Real.exp (-A) := by
      have hem : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [hwi])
      simpa only [hem] using hsm w.re ((abs_re_le_norm w).trans hn)
    have hc : (barrier w).re ≤ 1 := by
      rw [barrier_re,hwi]
      nlinarith [sq_nonneg w.re]
    calc
      _ ≤ Real.exp (-A) * Real.exp (A * (barrier w).re) :=
        mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
      _ ≤ 1 := by rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith
  have hzu : z ∈ upper := ⟨by simp [mem_closedBall]; linarith, hi⟩
  have hG := norm_le_of_forall_mem_frontier_norm_le hbnd dg.diffContOnCl hfront
    (subset_closure hzu)
  rw [gm] at hG
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (A * (barrier z).re))).mp
  refine hG.trans ?_
  rw [← Real.exp_add, Real.one_le_exp_iff]
  nlinarith [barrier_mid hz]

theorem disc_bound (ha : 0 ≤ A)
    (hd : DifferentiableOn ℂ f (closedBall 0 1))
    (hb : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ 1)
    (hsm : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ Real.exp (-A))
    (hz : ‖z‖ ≤ 1/8) : ‖f z‖ ≤ Real.exp (-A/2) := by
  rcases le_total 0 z.im with hi|hi
  · exact upper_bound ha hd hb hsm hz hi
  have hneg : DifferentiableOn ℂ (fun w : ℂ => -w) (closedBall 0 1) := by fun_prop
  have hmap : MapsTo (fun w : ℂ => -w) (closedBall 0 1) (closedBall 0 1) := by
    intro w hw
    simpa [mem_closedBall] using hw
  have h := upper_bound (f := fun w => f (-w)) ha (hd.comp hneg hmap)
    (fun w hw => hb (-w) (by simpa using hw))
    (fun x hx => by simpa using hsm (-x) (by simpa using hx))
    (show ‖-z‖ ≤ 1/8 by simpa using hz) (by simpa using hi)
  simpa using h

/-- One continuation step, proved from the three-lines theorem by
mapping a strip into the ball with an exponential. -/
theorem double_radius {r : ℝ} {c : ℂ}
    (hd : DifferentiableOn ℂ f (closedBall c (4*r)))
    (hb : ∀ w ∈ closedBall c (4*r), ‖f w‖ ≤ 1)
    (hsm : ∀ w ∈ closedBall c r, ‖f w‖ ≤ Real.exp (-A))
    (hz : z ∈ closedBall c (2*r)) : ‖f z‖ ≤ Real.exp (-A/2) := by
  let G := fun w : ℂ => c + Complex.exp ((2*w-1) * (Real.log 2 : ℂ)) * (z-c)
  have hG (w : ℂ) : dist (G w) c =
      Real.exp ((2*w.re-1)*Real.log 2) * dist z c := by
    unfold G
    generalize Real.log 2 = y
    simp [dist_eq_norm,norm_exp]
  have hmap : MapsTo G (verticalClosedStrip 0 1) (closedBall c (4*r)) := by
    intro w hw
    have hwr : w.re ≤ 1 := (show w.re ∈ Icc (0:ℝ) 1 from hw).2
    rw [mem_closedBall,hG]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have he : Real.exp ((2*w.re-1)*Real.log 2) ≤ (2:ℝ) := by
      apply (Real.exp_le_exp.mpr (show (2*w.re-1)*Real.log 2 ≤ Real.log 2 by nlinarith)).trans
      rw [Real.exp_log (by norm_num)]
    refine (mul_le_mul_of_nonneg_right he dist_nonneg).trans ?_
    rw [mem_closedBall] at hz
    linarith
  have dc : DifferentiableOn ℂ (fun w => f (G w)) (verticalClosedStrip 0 1) := by
    apply hd.comp (f := G) _ hmap
    unfold G
    fun_prop
  have hs : closure (verticalStrip 0 1) ⊆ verticalClosedStrip 0 1 :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
  have hbdd : BddAbove ((norm ∘ (f ∘ G)) '' verticalClosedStrip 0 1) := by
    use 1
    rintro _ ⟨w,hw,rfl⟩
    exact hb _ (hmap hw)
  have ha : ∀ w ∈ re ⁻¹' {0}, ‖(f ∘ G) w‖ ≤ Real.exp (-A) := by
    intro w hw
    apply hsm
    change w.re = 0 at hw
    rw [mem_closedBall,hG,hw,mul_zero,zero_sub,neg_one_mul,Real.exp_neg,
      Real.exp_log (by norm_num)]
    rw [mem_closedBall] at hz
    linarith
  have hb' : ∀ w ∈ re ⁻¹' {1}, ‖(f ∘ G) w‖ ≤ 1 := by
    intro w hw
    change w.re = 1 at hw
    exact hb _ (hmap (show w.re ∈ Icc (0:ℝ) 1 by rw [hw]; exact ⟨zero_le_one,le_rfl⟩))
  have hm : (1/2:ℂ) ∈ verticalClosedStrip 0 1 := by
    change (1/2:ℂ).re ∈ Icc (0:ℝ) 1
    norm_num
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' (f ∘ G) hm
    (dc.mono hs).diffContOnCl hbdd ha hb'
  rw [Function.comp_apply, show G (1/2) = z by simp [G], Real.one_rpow, mul_one, ← Real.exp_mul] at h
  convert h using 2
  norm_num
  ring

/-- Moving the disc center by at most r costs a factor two in the
negative logarithm of the smallness estimate. -/
theorem chain (r : ℝ) (c : ℕ → ℂ) (n : ℕ)
    (hd : ∀ i < n, DifferentiableOn ℂ f (closedBall (c i) (4*r)))
    (hb : ∀ i < n, ∀ w ∈ closedBall (c i) (4*r), ‖f w‖ ≤ 1)
    (hs : ∀ i < n, dist (c (i+1)) (c i) ≤ r)
    (hsm : ∀ w ∈ closedBall (c 0) r, ‖f w‖ ≤ Real.exp (-A)) :
    ∀ w ∈ closedBall (c n) r, ‖f w‖ ≤ Real.exp (-A / 2^n) := by
  induction n with
  | zero => simpa using hsm
  | succ n ih =>
    have hi := ih (fun i h => hd _ (Nat.lt_succ_of_lt h))
      (fun i h => hb _ (Nat.lt_succ_of_lt h)) (fun i h => hs _ (Nat.lt_succ_of_lt h))
    intro w hw
    have hw' : w ∈ closedBall (c n) (2*r) := by
      rw [mem_closedBall, two_mul]
      exact (dist_triangle _ (c (n+1)) _).trans
        (add_le_add (mem_closedBall.mp hw) (hs n (Nat.lt_succ_self n)))
    rw [show -A / 2^(n+1) = -(A / 2^n)/2 by rw [pow_succ]; ring]
    exact double_radius (hd n (Nat.lt_succ_self n)) (hb n (Nat.lt_succ_self n))
      (A := A/2^n) (by simpa [neg_div] using hi) hw'

/-- Full propagation along a chain. The hypothesis of exponential
smallness is imposed only on the real diameter of the first disc. -/
theorem propagate {r : ℝ} (hr : 0 < r) (ha : 0 ≤ A)
    (c : ℕ → ℂ) (n : ℕ)
    (hd : ∀ i ≤ n, DifferentiableOn ℂ f (closedBall (c i) (8*r)))
    (hb : ∀ i ≤ n, ∀ w ∈ closedBall (c i) (8*r), ‖f w‖ ≤ 1)
    (hs : ∀ i < n, dist (c (i+1)) (c i) ≤ r)
    (hsm : ∀ x : ℝ, |x| ≤ 8*r → ‖f (c 0 + x)‖ ≤ Real.exp (-A)) :
    ‖f (c n)‖ ≤ Real.exp (-(A/2)/2^n) := by
  let G := fun z : ℂ => c 0 + ((8*r : ℝ) : ℂ)*z
  have hm : MapsTo G (closedBall 0 1) (closedBall (c 0) (8*r)) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    rw [mem_closedBall,dist_eq_norm]
    unfold G
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hz
  have hdG : DifferentiableOn ℂ (f ∘ G) (closedBall 0 1) :=
    (hd 0 (Nat.zero_le n)).comp (by unfold G; fun_prop) hm
  have hbG : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(f ∘ G) z‖ ≤ 1 :=
    fun z hz => hb 0 (Nat.zero_le n) _ (hm (by simpa [mem_closedBall] using hz))
  have hsmG : ∀ x : ℝ, |x| ≤ 1 → ‖(f ∘ G) x‖ ≤ Real.exp (-A) := by
    intro x hx
    have hxr : |8*r*x| ≤ 8*r := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 8*r)]
      exact mul_le_of_le_one_right (by positivity) hx
    simpa [G] using hsm _ hxr
  have hinit : ∀ w ∈ closedBall (c 0) r, ‖f w‖ ≤ Real.exp (-(A/2)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm] at hw
    let z : ℂ := (w-c 0)/((8*r:ℝ):ℂ)
    have hz : ‖z‖ ≤ 1/8 := by
      unfold z
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg
        (by positivity : 0 ≤ 8*r),div_le_iff₀ (by positivity)]
      linarith
    have he : G z = w := by
      have hh : ((8*r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      unfold G z
      rw [mul_div_cancel₀ _ hh,add_sub_cancel]
    have H := disc_bound ha hdG hbG hsmG hz
    rwa [Function.comp_apply,he,neg_div] at H
  exact chain r c n
    (fun i hi => (hd i hi.le).mono (closedBall_subset_closedBall (by linarith)))
    (fun i hi w hw => hb i hi.le w (closedBall_subset_closedBall (by linarith) hw))
    hs hinit _ (mem_closedBall_self hr.le)
end Snitch.Propagation
