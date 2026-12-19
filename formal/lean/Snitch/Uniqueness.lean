/-
Port of `formal/coq/Uniqueness.v`: a trajectory that stays away from the
pursuer cannot start at the same point as one caught during that
interval.  The proof uses a positive minimum of the gap (only for the
avoiding trajectory) and an exponentially weighted squared distance.

Difference from Coq: continuity of the pursuer on `[0,T]` is obtained
directly as a Lipschitz bound on the interval, instead of through the
clamped extension `extendH`.
-/
import Snitch.Geometry

noncomputable section
namespace Snitch

open Set

def gap (S H : Path) (t : ℝ) : ℝ := range (X S t - X H t) (Y S t - Y H t)

theorem positive_gap (S H : Path) (t : ℝ) (ne : S t ≠ H t) : 0 < gap S H t := by
  apply Real.sqrt_pos.2
  unfold norm2 X Y
  by_contra h
  push Not at h
  have h1 : (S t).1 - (H t).1 = 0 := by nlinarith [sq_nonneg ((S t).1 - (H t).1), sq_nonneg ((S t).2 - (H t).2)]
  have h2 : (S t).2 - (H t).2 = 0 := by nlinarith [sq_nonneg ((S t).1 - (H t).1), sq_nonneg ((S t).2 - (H t).2)]
  exact ne (Prod.ext (by linarith) (by linarith))

theorem length_eq_range (x y : ℝ) : length x y = range x y := by
  unfold length length2 range norm2; congr 1; ring

theorem model_target (v : ℝ) (H S : Path) (t : ℝ) (ne : S t ≠ H t) (o : Outward v H S t) :
    targetAt v (X H) (Y H) (X S) (Y S) t := by
  refine ⟨positive_gap S H t ne, ?_, ?_⟩
  · have := o.1; simp only [length_eq_range, mul_div_assoc] at this; exact this
  · have := o.2; simp only [length_eq_range, mul_div_assoc] at this; exact this

/-- The pursuer's coordinates are 1-Lipschitz on `[0,T]`. -/
theorem admissible_coord (H : Path) (T : ℝ) (ha : Admissible H T) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |X H t - X H s| ≤ |t - s| ∧ |Y H t - Y H s| ≤ |t - s| := by
  obtain ⟨-, -, lip⟩ := ha
  have key : (X H t - X H s) ^ 2 + (Y H t - Y H s) ^ 2 ≤ (t - s) ^ 2 := by
    rcases le_total s t with st | ts
    · simpa [sqdist, length2, X, Y, sq] using lip s t hs.1 st ht.2
    · have := lip t s ht.1 ts hs.2
      simp only [sqdist, length2, X, Y] at this ⊢; nlinarith
  constructor <;> apply sq_le_sq.1 <;> nlinarith [sq_nonneg (X H t - X H s), sq_nonneg (Y H t - Y H s)]

theorem coord_contOn (f : ℝ → ℝ) (T : ℝ)
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |f t - f s| ≤ |t - s|) : ContinuousOn f (Icc 0 T) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro e he
  refine ⟨e, he, fun {s} hs hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  exact lt_of_le_of_lt (h t ht s hs) hd

theorem gap_contOn (S H : Path) (T b : ℝ) (ha : Admissible H T) (hb : b ≤ T)
    (c : ∀ t, 0 ≤ t ∧ t ≤ b → ContinuousAt' S t) : ContinuousOn (gap S H) (Icc 0 b) := by
  have hX : ContinuousOn (X H) (Icc 0 b) :=
    (coord_contOn _ T (fun s hs t ht => (admissible_coord H T ha hs ht).1)).mono
      (Icc_subset_Icc le_rfl hb)
  have hY : ContinuousOn (Y H) (Icc 0 b) :=
    (coord_contOn _ T (fun s hs t ht => (admissible_coord H T ha hs ht).2)).mono
      (Icc_subset_Icc le_rfl hb)
  have sX : ContinuousOn (X S) (Icc 0 b) := fun t ht => (c t ht).1.continuousWithinAt
  have sY : ContinuousOn (Y S) (Icc 0 b) := fun t ht => (c t ht).2.continuousWithinAt
  unfold gap range norm2
  exact (((sX.sub hX).pow 2).add ((sY.sub hY).pow 2)).sqrt

theorem gap_min (H S : Path) (T b : ℝ) (ha : Admissible H T) (hb : 0 ≤ b ∧ b ≤ T)
    (c : ∀ t, 0 ≤ t ∧ t ≤ b → ContinuousAt' S t)
    (ne : ∀ t, 0 ≤ t ∧ t ≤ b → S t ≠ H t) :
    ∃ m, 0 < m ∧ ∀ t, 0 ≤ t ∧ t ≤ b → m ≤ gap S H t := by
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hb.1)
    (gap_contOn S H T b ha hb.2 c)
  exact ⟨gap S H s, positive_gap S H s (ne s hs), fun t ht => hmin ht⟩

theorem rate_alg (V m r s p q P Q : ℝ) (hV : 0 ≤ V) (hm : 0 < m) (hr : 0 < r) (hms : m ≤ s)
    (hr2 : r ^ 2 = p ^ 2 + q ^ 2) (hs2 : s ^ 2 = P ^ 2 + Q ^ 2) :
    2 * V * (r + s) * (1 - (p / r * (P / s) + q / r * (Q / s)))
      ≤ 4 * V / m * ((p - P) ^ 2 + (q - Q) ^ 2) := by
  have hs : 0 < s := lt_of_lt_of_le hm hms
  set e := p * P + q * Q with he
  have hcs := abs_le.1 (cs_bound p q P Q r s hr.le hs.le hr2 hs2)
  have hdot : p / r * (P / s) + q / r * (Q / s) = e / (r * s) := by rw [he]; field_simp
  have hD : (p - P) ^ 2 + (q - Q) ^ 2 = r ^ 2 + s ^ 2 - 2 * e := by rw [hr2, hs2, he]; ring
  rw [hdot, hD]
  have hrs : 0 < r * s := mul_pos hr hs
  -- (r+s)^2 (rs - e) ≤ 2 rs (r^2+s^2-2e), the identity being (r-s)^2 (rs+e) ≥ 0
  have chord : (r + s) ^ 2 * (r * s - e) ≤ 2 * (r * s) * (r ^ 2 + s ^ 2 - 2 * e) := by
    nlinarith [mul_nonneg (sq_nonneg (r - s)) (by linarith : 0 ≤ r * s + e)]
  have one : 0 ≤ r * s - e := by linarith
  have lhs : 2 * V * (r + s) * (1 - e / (r * s)) = 2 * V * (r + s) * (r * s - e) / (r * s) := by
    field_simp
  rw [lhs, div_le_iff₀ hrs]
  have h1 : m * (r + s) ≤ (r + s) ^ 2 := by nlinarith
  have h2 : 2 * V * (r + s) * (r * s - e) * m ≤ 2 * V * ((r + s) ^ 2 * (r * s - e)) := by
    have := mul_le_mul_of_nonneg_right h1 one
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 2 * V)]
  have h3 : 2 * V * ((r + s) ^ 2 * (r * s - e)) ≤ 2 * V * (2 * (r * s) * (r ^ 2 + s ^ 2 - 2 * e)) :=
    mul_le_mul_of_nonneg_left chord (by linarith)
  have : 4 * V / m * (r ^ 2 + s ^ 2 - 2 * e) * (r * s) * m
      = 2 * V * (2 * (r * s) * (r ^ 2 + s ^ 2 - 2 * e)) := by field_simp; ring
  nlinarith

theorem rate_bound (V : ℝ) (hx hy x y u v : ℝ → ℝ) (t m : ℝ) (hV : 0 ≤ V) (hm : 0 < m)
    (hr : 0 < rA hx hy x y t) (hs : m ≤ rA hx hy u v t) :
    sepRate V hx hy x y u v t ≤ 4 * V / m * distSq x y u v t := by
  have hr2 := range_sq (x t - hx t) (y t - hy t)
  have hs2 := range_sq (u t - hx t) (v t - hy t)
  simp only [norm2] at hr2 hs2
  have := rate_alg V m _ _ _ _ _ _ hV hm hr hs hr2 hs2
  unfold sepRate distSq norm2
  convert this using 2; ring

theorem weighted_gronwall (f df : ℝ → ℝ) (b k : ℝ) (hb : 0 ≤ b) (z : f 0 = 0)
    (c : ∀ t, 0 ≤ t ∧ t ≤ b → ContinuousAt f t)
    (D : ∀ t, 0 < t ∧ t < b → HasDerivAt f (df t) t ∧ df t ≤ k * f t) :
    f b ≤ 0 := by
  rcases hb.lt_or_eq with hb | rfl
  · set w : ℝ → ℝ := fun t => Real.exp (-k * t) with hw
    have dw : ∀ t, HasDerivAt w (w t * (-k)) t := by
      intro t
      have := ((hasDerivAt_id t).const_mul (-k)).exp
      simpa [hw, mul_comm] using this
    obtain ⟨t, ht, E⟩ := interval_slope (fun s => w s * f s)
      (fun t => w t * (-k) * f t + w t * df t) 0 b hb
      (fun t ht => (dw t).continuousAt.mul (c t ht))
      (fun t ht => (dw t).mul (D t ht).1)
    have W : ∀ s, 0 < w s := fun s => Real.exp_pos _
    have A : w t * (-k) * f t + w t * df t ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (D t ht).2 (W t).le
      nlinarith
    simp only [z, mul_zero, sub_zero] at E
    have : w b * f b ≤ 0 := by rw [E]; nlinarith
    by_contra hpos; push Not at hpos
    exact absurd this (not_le.2 (mul_pos (W b) hpos))
  · exact z.le

theorem distSq_contAt (S U : Path) (t : ℝ) (s : ContinuousAt' S t) (u : ContinuousAt' U t) :
    ContinuousAt (distSq (X S) (Y S) (X U) (Y U)) t := by
  unfold distSq norm2
  exact ((s.1.sub u.1).pow 2).add ((s.2.sub u.2).pow 2)

/-- The second path is assumed alive through `b`; the first may make
contact at `b`. -/
theorem agree_until (v : ℝ) (H S U : Path) (T b : ℝ)
    (hv : 0 ≤ v) (ha : Admissible H T) (hb : 0 ≤ b ∧ b ≤ T) (hi : S 0 = U 0)
    (cs : ∀ t, 0 ≤ t ∧ t ≤ b → ContinuousAt' S t)
    (cu : ∀ t, 0 ≤ t ∧ t ≤ b → ContinuousAt' U t)
    (ns : ∀ t, 0 ≤ t ∧ t < b → S t ≠ H t)
    (nu : ∀ t, 0 ≤ t ∧ t ≤ b → U t ≠ H t)
    (os : ∀ t, 0 < t ∧ t < b → Outward v H S t)
    (ou : ∀ t, 0 < t ∧ t < b → Outward v H U t) :
    S b = U b := by
  obtain ⟨m, hm, M⟩ := gap_min H U T b ha hb cu nu
  set F := distSq (X S) (Y S) (X U) (Y U)
  have Z : F 0 = 0 := by simp [F, distSq, norm2, X, Y, hi]
  have L : F b ≤ 0 := by
    apply weighted_gronwall F (sepRate v (X H) (Y H) (X S) (Y S) (X U) (Y U)) b (4 * v / m)
      hb.1 Z (fun t ht => distSq_contAt S U t (cs t ht) (cu t ht))
    intro t ht
    have A := model_target v H S t (ns t ⟨ht.1.le, ht.2⟩) (os t ht)
    have B := model_target v H U t (nu t ⟨ht.1.le, ht.2.le⟩) (ou t ht)
    exact ⟨(separation_D v _ _ _ _ _ _ t hv A B).1,
      rate_bound v _ _ _ _ _ _ t m hv hm A.1 (M t ⟨ht.1.le, ht.2.le⟩)⟩
  simp only [F, distSq, norm2, X, Y] at L
  have h1 : (S b).1 - (U b).1 = 0 := by nlinarith [sq_nonneg ((S b).1 - (U b).1), sq_nonneg ((S b).2 - (U b).2)]
  have h2 : (S b).2 - (U b).2 = 0 := by nlinarith [sq_nonneg ((S b).1 - (U b).1), sq_nonneg ((S b).2 - (U b).2)]
  exact Prod.ext (by linarith) (by linarith)

theorem cannot_avoid_hit (v : ℝ) (H S U : Path) (x : Point) (T b : ℝ)
    (hv : 0 ≤ v) (ha : Admissible H T) (hb : b ≤ T)
    (hit : FirstHit v H S x b) (init : U 0 = x)
    (cu : ∀ t, 0 ≤ t ∧ t ≤ b → ContinuousAt' U t)
    (ou : ∀ t, 0 < t ∧ t < b → Outward v H U t) :
    ¬ (∀ t, 0 ≤ t ∧ t ≤ b → U t ≠ H t) := by
  intro nu
  obtain ⟨i, b0, cs, ns, os, hf⟩ := hit
  have E := agree_until v H S U T b hv ha ⟨b0, hb⟩ (i.trans init.symm) cs cu ns nu os ou
  exact nu b ⟨b0, le_rfl⟩ (E ▸ hf)

theorem unique_hit_time (v : ℝ) (H S U : Path) (x : Point) (T b c : ℝ)
    (hv : 0 ≤ v) (ha : Admissible H T) (hb : b ≤ T) (hc : c ≤ T)
    (s : FirstHit v H S x b) (u : FirstHit v H U x c) : b = c := by
  rcases lt_trichotomy b c with L | E | L
  · exfalso
    obtain ⟨i, _, cu, nu, ou, _⟩ := u
    exact cannot_avoid_hit v H S U x T b hv ha hb s i
      (fun t ht => cu t ⟨ht.1, ht.2.trans L.le⟩) (fun t ht => ou t ⟨ht.1, ht.2.trans L⟩)
      (fun t ht => nu t ⟨ht.1, lt_of_le_of_lt ht.2 L⟩)
  · exact E
  · exfalso
    obtain ⟨i, _, cs, ns, os, _⟩ := s
    exact cannot_avoid_hit v H U S x T c hv ha hc u i
      (fun t ht => cs t ⟨ht.1, ht.2.trans L.le⟩) (fun t ht => os t ⟨ht.1, ht.2.trans L⟩)
      (fun t ht => ns t ⟨ht.1, lt_of_le_of_lt ht.2 L⟩)

end Snitch
end
