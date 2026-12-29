import Snitch.Ordered
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Order.Filter.Finite

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace Interval NNReal

noncomputable section
namespace Snitch.Dual

variable {v c r R D y q l a k s t b z : ℝ}

/-- Scalar condition used in the proof of (19.3). -/
def Test (v c a k q : ℝ) : Prop :=
  ∀ y l : ℝ, 1 ≤ y → 0 ≤ l → 0 < y^2-q^2 →
    (y^2-q^2)*l^2 = 4*(1-q^2) →
    k*(k+c) ≤ c*(v*a)*y+(v*a)^2*y^2*l^2/4

def cubic (A c k m y : ℝ) :=
  c*A*y^3 + (A^2*(1-m^2)-k*(k+c))*y^2 - c*A*m^2*y + k*(k+c)*m^2

/-- The continuum test on a whole interval follows from its one cubic.
We use a limit-free argument also at y = m = 1. -/
lemma cubic_test {m : ℝ}
    (hm : m ≤ 1) (hq : |q| ≤ m)
    (h : ∀ x : ℝ, 1 ≤ x → 0 ≤ cubic (v*a) c k m x) :
    Test v c a k q := by
  intro y l hy hl hp he
  have hmn := (abs_nonneg q).trans hq
  have hm2 := pow_le_pow_left₀ (abs_nonneg q) hq 2
  rw [sq_abs] at hm2
  have hh := h y hy
  unfold cubic at hh
  by_cases hmy : m = y
  · have hy1 : y = 1 := by linarith
    have hm1 : m = 1 := by linarith
    have hc1 : k*(k+c) ≤ c*(v*a) := by
      have hh' : ∀ᶠ x : ℝ in 𝓝[>] 1, k*(k+c) ≤ c*(v*a)*x := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        change 1 < x at hx
        have ho := h x hx.le
        rw [cubic, hm1] at ho
        apply le_of_mul_le_mul_right _ (show 0 < x^2-1 by nlinarith)
        linarith
      have ht : Tendsto (fun x : ℝ => c*(v*a)*x) (𝓝[>] 1) (𝓝 (c*(v*a))) := by
        have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using ((tendsto_const_nhds (x := c*(v*a))).mul hx)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds ht hh'
    rw [hy1, mul_one]
    exact hc1.trans (le_add_of_nonneg_right (by positivity))
  have hsep : 0 < y^2-m^2 := by
    have hlt : m < y := lt_of_le_of_ne (hm.trans hy) hmy
    nlinarith
  have hcomp : 4*(1-m^2) ≤ (y^2-m^2)*l^2 := by
    apply le_of_mul_le_mul_right _ hp
    have hx := mul_nonneg (sub_nonneg.mpr hm2)
      (show 0 ≤ y^2-1 by nlinarith)
    linarith [congrArg (fun w : ℝ => (y^2-m^2)*w) he]
  apply le_of_mul_le_mul_right _ hsep
  have hh2 := mul_le_mul_of_nonneg_left hcomp (sq_nonneg (v*a*y))
  linarith

lemma geometry (hr : 0 < r) (hR : 0 < R) (hd : 0 < D)
    (he : D^2 - (R-r)^2 = R*r*l^2) :
    0 < ((R+r)/D)^2 - ((R-r)/D)^2 ∧
    (((R+r)/D)^2 - ((R-r)/D)^2)*l^2 = 4*(1-((R-r)/D)^2) := by
  have hi : ((R+r)/D)^2 - ((R-r)/D)^2 = 4*R*r/D^2 := by
    field_simp
    ring
  rw [hi]
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X Y u : E}

lemma steer (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hu : ‖u‖ ≤ 1)
    (hc : 0 ≤ c) (hv : 0 ≤ v) (ha : 0 < a) (hy : 1 ≤ y)
    (h : k*(k+c) ≤ c*(v*a)*y + (v*a)^2*y^2*‖X-Y‖^2/4) :
    0 ≤ a*(v*y*‖X-Y‖^2/2) - k*(v-⟪u,X⟫) +
      (k+c)*(v-⟪u,Y⟫) + c*(1-v) := by
  have hi : ‖c • Y - k • (X-Y)‖^2 = c^2+k*(k+c)*‖X-Y‖^2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, norm_sub_sq_real,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm Y X, hX, hY]
    ring
  have htt : 0 ≤ y := by linarith
  have hn : ‖c • Y - k • (X-Y)‖ ≤ a*(v*y*‖X-Y‖^2/2)+c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hi]
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖X-Y‖)]
  have hcs := (abs_le.mp ((abs_real_inner_le_norm u (c • Y - k • (X-Y))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hn))).2
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right] at hcs
  linarith

structure Piece where
  dom : Set ℝ
  closed : IsClosed dom
  intercept : ℝ
  slope : ℝ
  pos : 0 < intercept

/-- A finite certificate. The scalar function can have corners. -/
structure Certificate {ι : Type*} (v c : ℝ) (g : ℝ → ℝ) (p : ι → Piece) : Prop where
  lip : ∃ L : ℝ≥0, LipschitzOnWith L g (Icc (-1) 1)
  one : g 1 = 1
  cover : ∀ x : ℝ, |x| ≤ 1 → ∃ i, x ∈ (p i).dom
  value : ∀ i x, x ∈ (p i).dom → g x = (p i).intercept - (p i).slope*x
  test : ∀ i x, x ∈ (p i).dom → Test v c (p i).intercept (p i).slope x

variable {H S Q : ℝ → E} {g : ℝ → ℝ} {ι : Type*} {p : ι → Piece}

def ratio (H S Q : ℝ → E) (t : ℝ) :=
  chordQ ‖Q t - H t‖ ‖S t - H t‖ ‖Q t - S t‖

def cost (v c : ℝ) (g : ℝ → ℝ) (H S Q : ℝ → E) (t : ℝ) :=
  ‖Q t-S t‖*g (ratio H S Q t) + c*‖S t-H t‖ + c*(1-v)*t

def plane (v c a k : ℝ) (H S Q : ℝ → E) (t : ℝ) :=
  a*‖Q t-S t‖ - k*‖Q t-H t‖ + (k+c)*‖S t-H t‖ + c*(1-v)*t

lemma plane_slope (hv : 0 ≤ v) (hc : 0 ≤ c) (ha : 0 < a)
    (hp : Hit v H S z) (hq : Hit v H Q b) (hzb : z ≤ b) (ht : t ∈ Ioo 0 z)
    (hd : DifferentiableAt ℝ H t) (hu : ‖deriv H t‖ ≤ 1) (hdist : 0 < ‖Q t - S t‖)
    (h : Test v c a k (ratio H S Q t)) :
    DifferentiableAt ℝ (plane v c a k H S Q) t ∧ 0 ≤ deriv (plane v c a k H S Q) t := by
  have ht' : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans_le hzb⟩
  have hX := sub_ne_zero.mpr (hq.apart t ⟨ht'.1.le,ht'.2⟩)
  have hY := sub_ne_zero.mpr (hp.apart t ⟨ht.1.le,ht.2⟩)
  have hlen := chord_norm hX hY
  have hinner := chord_inner hX hY
  have hsum := norm_sub_le (Q t-H t) (S t-H t)
  rw [sub_sub_sub_cancel_right] at hlen hinner hsum
  have hgeo := geometry (norm_pos_iff.mpr hY) (norm_pos_iff.mpr hX) hdist hlen
  have hy : 1 ≤ (‖Q t-H t‖+‖S t-H t‖)/‖Q t-S t‖ := (one_le_div hdist).mpr hsum
  have hsteer := steer (bearing_norm _ hX) (bearing_norm _ hY) hu hc hv ha hy
    (h _ _ hy (norm_nonneg _) hgeo.1 hgeo.2)
  have hD := ((hq.law t ht').sub (hp.law t ht)).norm_sq.sqrt (pow_ne_zero 2 hdist.ne')
  simp only [Pi.sub_apply, Real.sqrt_sq (norm_nonneg _), ← smul_sub,
    real_inner_smul_right] at hD
  have hplane := (((hD.const_mul a).sub ((range_deriv hq ht' hd).const_mul k)).add
    ((range_deriv hp ht hd).const_mul (k+c))).add ((hasDerivAt_id' t).const_mul (c*(1-v)))
  refine ⟨hplane.differentiableAt, ?_⟩
  rw [show deriv (plane v c a k H S Q) t = _ from hplane.deriv]
  simp only [mul_one]
  have he : 2 * (v * ⟪Q t-S t,bearing (Q t-H t)-bearing (S t-H t)⟫) /
      (2 * ‖Q t-S t‖) = v*((‖Q t-H t‖+‖S t-H t‖)/‖Q t-S t‖)*
        ‖bearing (Q t-H t)-bearing (S t-H t)‖^2/2 := by
    field_simp
    linarith [congrArg (fun x : ℝ => v*x) hinner]
  rw [he]
  exact hsteer


lemma cost_ac (hv : 0 ≤ v) (hp : Hit v H S z) (hq : Hit v H Q b)
    (hH : LipschitzOnWith 1 H (Icc 0 b)) (hzb : z ≤ b) (hs : 0 ≤ s) (hsz : s ≤ z)
    (hdist : ∀ t ∈ Icc s z, 0 < ‖Q t-S t‖) (h : Certificate v c g p) :
    AbsolutelyContinuousOnInterval (cost v c g H S Q) s z ∧
    AbsolutelyContinuousOnInterval (ratio H S Q) s z := by
  have ha : uIcc s z ⊆ Icc 0 z := by rw [uIcc_of_le hsz]; exact Icc_subset_Icc_left hs
  have hb : uIcc s z ⊆ Icc 0 b := ha.trans (Icc_subset_Icc_right hzb)
  have hX := (hq.lip hv).mono hb
  have hY := (hp.lip hv).mono ha
  have hU := hH.mono hb
  have hD : AbsolutelyContinuousOnInterval (fun r => ‖Q r - S r‖) s z :=
    (lipschitzWith_one_norm.comp_lipschitzOnWith (hX.sub hY)).absolutelyContinuousOnInterval
  have hi : AbsolutelyContinuousOnInterval (fun r => ‖S r - H r‖) s z :=
    (lipschitzWith_one_norm.comp_lipschitzOnWith (hY.sub hU)).absolutelyContinuousOnInterval
  have hn : AbsolutelyContinuousOnInterval (fun r => ‖Q r - H r‖ - ‖S r - H r‖) s z :=
    (lipschitzWith_one_norm.comp_lipschitzOnWith (hX.sub hU)).absolutelyContinuousOnInterval.sub hi
  rw [← uIcc_of_le hsz] at hdist
  have hr : AbsolutelyContinuousOnInterval (ratio H S Q) s z := by
    unfold ratio
    simp only [chordQ, div_eq_mul_inv]
    exact hn.mul (ac_inv_pos hD hdist)
  obtain ⟨_,hL⟩ := h.lip
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) s z :=
    (LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval
  refine ⟨((hD.mul (hL.comp_absolutelyContinuousOnInterval ?_ hr)).add
    (hi.const_mul c)).add (hid.const_mul (c*(1-v))),hr⟩
  intro t ht
  have hd := abs_norm_sub_norm_le (Q t - H t) (S t - H t)
  rw [sub_sub_sub_cancel_right] at hd
  exact abs_le.mp (chordQ_le (hdist t ht) hd)

variable [Finite ι]

/-- At a corner, use a piece occurring on an accumulating sequence.
Neither a chosen side nor a nonzero derivative of the ratio is needed. -/
lemma cost_slope (hv : 0 ≤ v) (hc : 0 ≤ c) (hp : Hit v H S z) (hq : Hit v H Q b)
    (hzb : z ≤ b) (hs : 0 ≤ s) (ht : t ∈ Ioo s z)
    (hd : DifferentiableAt ℝ H t) (hu : ‖deriv H t‖ ≤ 1)
    (hdist : ∀ r ∈ Icc s z, 0 < ‖Q r-S r‖) (h : Certificate v c g p)
    (hco : DifferentiableAt ℝ (cost v c g H S Q) t)
    (hr : ContinuousAt (ratio H S Q) t) :
    0 ≤ deriv (cost v c g H S Q) t := by
  have hev : ∀ᶠ r in 𝓝[≠] t, r ∈ Icc s z :=
    nhdsWithin_le_nhds (Icc_mem_nhds ht.1 ht.2)
  have hfre : ∃ᶠ r in 𝓝[≠] t, ∃ i, ratio H S Q r ∈ (p i).dom := by
    refine (hev.mono ?_).frequently
    intro r hr'
    have hx := abs_norm_sub_norm_le (Q r - H r) (S r - H r)
    rw [sub_sub_sub_cancel_right] at hx
    exact h.cover _ (chordQ_le (hdist r hr') hx)
  obtain ⟨i,hi⟩ := frequently_exists.mp hfre
  have hm := (p i).closed.mem_of_frequently_of_tendsto hi (hr.tendsto.mono_left
    nhdsWithin_le_nhds)
  have hu' := plane_slope hv hc (p i).pos hp hq hzb ⟨hs.trans_lt ht.1,ht.2⟩ hd hu
    (hdist t ⟨ht.1.le,ht.2.le⟩) (h.test _ _ hm)
  have hfr : ∃ᶠ r in 𝓝[≠] t, (cost v c g H S Q -
      plane v c (p i).intercept (p i).slope H S Q) r = 0 := by
    refine (hi.and_eventually hev).mono ?_
    rintro r ⟨hi',hr'⟩
    have hne := (hdist r hr').ne'
    rw [Pi.sub_apply, cost, plane, h.value _ _ hi', ratio, chordQ]
    field_simp
    ring
  have he := deriv_zero_of_frequently_const hfr
  rw [deriv_sub hco hu'.1, sub_eq_zero] at he
  exact he.symm ▸ hu'.2

variable [FiniteDimensional ℝ E]

/-- Round 19, eq. (19.3), from a finite piecewise certificate and exact hits.
No smoothness or piecewise linearity of the heading is assumed. -/
theorem dual_separation (hv : 0 ≤ v) (hc : 0 ≤ c) (hp : Hit v H S z)
    (hq : Hit v H Q b) (hH : LipschitzOnWith 1 H (Icc 0 b))
    (hzb : z ≤ b) (hs : 0 ≤ s) (hsz : s ≤ z)
    (hne : Q s ≠ S s) (h : Certificate v c g p) :
    (1-c)*(1-v)*(z-s)+c*‖S s-H s‖+‖Q s-S s‖*g (ratio H S Q s) ≤ (1-v)*(b-s) := by
  have hdist : ∀ r ∈ Icc s z, 0 < ‖Q r-S r‖ := by
    intro r hr
    rw [norm_sub_rev]
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))).trans_le
      (noncontraction hv hp hq hzb hs hr.1 hr.2)
  have hac := cost_ac hv hp hq hH hzb hs hsz hdist h
  have hdiff := hac.1.ae_differentiableAt
  have hcont := hac.2.continuousOn
  rw [uIcc_of_le hsz] at hdiff hcont
  have hg : 0 ≤ ∫ r in s..z, deriv (cost v c g H S Q) r := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hsz
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc s z)),
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) z),
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) s),
      ae_restrict_of_ae hH.ae_differentiableWithinAt_of_mem_real,
      ae_restrict_of_ae hdiff] with r hr hrz hrs hd hco
    have ht : r ∈ Ioo s z := ⟨lt_of_le_of_ne hr.1 (Ne.symm hrs),lt_of_le_of_ne hr.2 hrz⟩
    have hnb := Icc_mem_nhds (hs.trans_lt ht.1) (ht.2.trans_le hzb)
    exact cost_slope hv hc hp hq hzb hs ht
      ((hd ⟨hs.trans hr.1,hr.2.trans hzb⟩).differentiableAt hnb)
      (norm_deriv_le_of_lipschitzOn hnb hH) hdist h (hco hr)
      (hcont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  rw [hac.1.integral_deriv_eq_sub, sub_nonneg] at hg
  have hd := hdist z ⟨hsz,le_rfl⟩
  rw [hp.meet] at hd
  have hu : ratio H S Q z = 1 := by
    rw [ratio, hp.meet, sub_self, norm_zero, chordQ, sub_zero, div_self hd.ne']
  rw [cost, cost, hu, hp.meet, sub_self, norm_zero, h.one] at hg
  linarith [closing hv hq hH hp.positive.le hzb]

lemma max_charge {M L F G A B Δ : ℝ} (hc1 : c ≤ 1)
    (hd : 0 ≤ Δ) (hg : 0 ≤ G) (hf : 0 ≤ F) (hm : L ≤ M)
    (ha : M + (1+F)*max (L-Δ) 0 ≤ A)
    (hb : (1-c)*A+c*M+G*Δ ≤ B) :
    (1+min ((1-c)*(1+F)) G)*L ≤ B := by
  let w := min ((1-c)*(1+F)) G
  have hwa : w ≤ (1-c)*(1+F) := min_le_left _ _
  have hwg : w ≤ G := min_le_right _ _
  have hn : 0 ≤ w := le_min (mul_nonneg (sub_nonneg.mpr hc1) (by linarith)) hg
  change (1+w)*L ≤ B
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hc1),
    mul_le_mul_of_nonneg_right hwg hd, mul_le_mul_of_nonneg_left
      (le_max_left (L-Δ) (0 : ℝ)) hn,
    mul_le_mul_of_nonneg_right hwa (le_max_right (L-Δ) (0 : ℝ))]

end Snitch.Dual
