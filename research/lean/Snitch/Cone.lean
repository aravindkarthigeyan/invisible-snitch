import Snitch.Ordered

open Set MeasureTheory
noncomputable section
namespace Snitch.Cone

variable {a b : ℝ} {h k c X Y : ℝ → ℝ}

lemma algebra {x y u v C : ℝ} (hc : 0 ≤ C) (hw : u^2+v^2=1) (hu : v^2 ≤ u^2) :
    C * (y^2-x^2) ≤ 2*y*(C*(u^2*y-u*v*x))-2*x*(C*(v^2*x-u*v*y)) := by
  have hmul := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hu))
    (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have he := congrArg (fun t => C * t * (y^2-x^2)) hw
  linarith

/-- Exponential separation of chords that start transverse to the common
axis. c = 2v/(r₁+r₂) and (X,Y) is the normalized sum of the bearings. -/
theorem transverse_growth (hab : a ≤ b) (cc : Continuous c)
    (ch : ContinuousOn h (Icc a b)) (ck : ContinuousOn k (Icc a b))
    (h0 : h a = 0)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt h (c t*((Y t)^2*h t-X t*Y t*k t)) t)
    (kd : ∀ t ∈ Ioo a b, HasDerivAt k (c t*((X t)^2*k t-X t*Y t*h t)) t)
    (hc : ∀ t ∈ Ioo a b, 0 ≤ c t)
    (hw : ∀ t ∈ Ioo a b, (X t)^2+(Y t)^2=1)
    (hu : ∀ t ∈ Ioo a b, (Y t)^2 ≤ (X t)^2) :
    (k a)^2 ≤ Real.exp (-(∫ t in a..b, c t)) * (k b)^2 := by
  let J := fun x => ∫ t in a..x, c t
  let F := fun t => Real.exp (-J t) * (k t ^ 2 - h t ^ 2)
  have hdJ : ∀ x, HasDerivAt J (c x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable a x)
      (cc.stronglyMeasurableAtFilter _ _) cc.continuousAt
  have cj : Continuous J := continuous_iff_continuousAt.mpr (fun t => (hdJ t).continuousAt)
  have cf : ContinuousOn F (Icc a b) :=
    cj.neg.rexp.continuousOn.mul ((ck.pow 2).sub (ch.pow 2))
  have hdF : ∀ t ∈ interior (Icc a b), DifferentiableAt ℝ F t ∧ 0 ≤ deriv F t := by
    rw [interior_Icc]
    intro t ht
    have H := (hdJ t).neg.exp.mul (((kd t ht).pow 2).sub ((hd t ht).pow 2))
    refine ⟨H.differentiableAt, ?_⟩
    rw [show deriv F t = _ from H.deriv]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have ha := algebra (x := h t) (y := k t) (hc t ht) (hw t ht) (hu t ht)
    linarith [mul_le_mul_of_nonneg_left ha (Real.exp_pos (-J t)).le]
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) cf
    (fun t ht => (hdF t ht).1.differentiableWithinAt) (fun t ht => (hdF t ht).2)
  have hbound := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hj : J a = 0 := by simp [J]
  simp only [F,h0,hj,neg_zero,Real.exp_zero,one_mul,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sub_zero] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _))
    (Real.exp_pos _).le)

end Snitch.Cone
