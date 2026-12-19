/-
Port of the first part of `formal/coq/Geometry.v`: norms, the mean value
step, and the separation identity for two targets fleeing one pursuer.
The straight-run invariants (`rho`, `b_coord`, …, `inverse_strict`) are
not yet ported.
-/
import Snitch.Model

noncomputable section
namespace Snitch

open Set

def norm2 (x y : ℝ) : ℝ := x ^ 2 + y ^ 2
def range (x y : ℝ) : ℝ := Real.sqrt (norm2 x y)

theorem norm2_nonneg (x y : ℝ) : 0 ≤ norm2 x y := by unfold norm2; positivity

theorem range_sq (x y : ℝ) : range x y ^ 2 = norm2 x y :=
  Real.sq_sqrt (norm2_nonneg x y)

theorem range_nonneg (x y : ℝ) : 0 ≤ range x y := Real.sqrt_nonneg _

theorem norm2_D (x y : ℝ → ℝ) (t dx dy : ℝ)
    (hX : HasDerivAt x dx t) (hY : HasDerivAt y dy t) :
    HasDerivAt (fun s => norm2 (x s) (y s)) (2 * (x t * dx + y t * dy)) t := by
  have h := (hX.mul hX).add (hY.mul hY)
  convert h using 1
  · funext s; simp only [norm2, Pi.add_apply, Pi.mul_apply]; ring
  · ring

/-- Mean value theorem with no derivative assumption at the endpoints. -/
theorem interval_slope (f df : ℝ → ℝ) (a b : ℝ) (ab : a < b)
    (C : ∀ t, a ≤ t ∧ t ≤ b → ContinuousAt f t)
    (D : ∀ t, a < t ∧ t < b → HasDerivAt f (df t) t) :
    ∃ t, (a < t ∧ t < b) ∧ f b - f a = df t * (b - a) := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f df ab
    (fun t ht => (C t ⟨ht.1, ht.2⟩).continuousWithinAt) (fun t ht => D t ⟨ht.1, ht.2⟩)
  refine ⟨c, ⟨hc.1, hc.2⟩, ?_⟩
  rw [e]; field_simp [(sub_pos.2 ab).ne']

theorem dot_bound (x y u v : ℝ) (A : norm2 x y = 1) (B : norm2 u v ≤ 1) :
    0 ≤ 1 - (x * u + y * v) := by
  unfold norm2 at *; nlinarith [sq_nonneg (x - u), sq_nonneg (y - v)]

/-- Radius of a target from the pursuer. -/
def rA (hx hy x y : ℝ → ℝ) (t : ℝ) : ℝ := range (x t - hx t) (y t - hy t)

def targetAt (V : ℝ) (hx hy x y : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < rA hx hy x y t ∧
  HasDerivAt x (V * ((x t - hx t) / rA hx hy x y t)) t ∧
  HasDerivAt y (V * ((y t - hy t) / rA hx hy x y t)) t

def distSq (x y u v : ℝ → ℝ) (t : ℝ) : ℝ := norm2 (x t - u t) (y t - v t)

def sepRate (V : ℝ) (hx hy x y u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * V * (rA hx hy x y t + rA hx hy u v t) *
    (1 - ((x t - hx t) / rA hx hy x y t * ((u t - hx t) / rA hx hy u v t)
        + (y t - hy t) / rA hx hy x y t * ((v t - hy t) / rA hx hy u v t)))

/-- Unit-vector bound: `|pP+qQ| ≤ rs` when `r²=p²+q²`, `s²=P²+Q²`. -/
theorem cs_bound (p q P Q r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr2 : r ^ 2 = p ^ 2 + q ^ 2) (hs2 : s ^ 2 = P ^ 2 + Q ^ 2) :
    |p * P + q * Q| ≤ r * s := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg hr hs)
  have : (p * P + q * Q) ^ 2 ≤ (p ^ 2 + q ^ 2) * (P ^ 2 + Q ^ 2) := by
    nlinarith [sq_nonneg (p * Q - q * P)]
  calc (p * P + q * Q) ^ 2 ≤ (p ^ 2 + q ^ 2) * (P ^ 2 + Q ^ 2) := this
    _ = (r * s) ^ 2 := by rw [← hr2, ← hs2]; ring

theorem sep_identity (V p q P Q r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hr2 : r ^ 2 = p ^ 2 + q ^ 2) (hs2 : s ^ 2 = P ^ 2 + Q ^ 2) :
    2 * ((p - P) * (V * (p / r) - V * (P / s)) + (q - Q) * (V * (q / r) - V * (Q / s)))
      = 2 * V * (r + s) * (1 - (p / r * (P / s) + q / r * (Q / s))) := by
  have key : 2 * ((p - P) * (V * (p / r) - V * (P / s)) + (q - Q) * (V * (q / r) - V * (Q / s)))
      - 2 * V * (r + s) * (1 - (p / r * (P / s) + q / r * (Q / s)))
      = 2 * V / (r * s) * (s * (p ^ 2 + q ^ 2 - r ^ 2) + r * (P ^ 2 + Q ^ 2 - s ^ 2)) := by
    field_simp; ring
  rw [← hr2, ← hs2] at key; simp at key; linarith

theorem sep_nonneg (V p q P Q r s : ℝ) (hV : 0 ≤ V) (hr : 0 < r) (hs : 0 < s)
    (hr2 : r ^ 2 = p ^ 2 + q ^ 2) (hs2 : s ^ 2 = P ^ 2 + Q ^ 2) :
    0 ≤ 2 * V * (r + s) * (1 - (p / r * (P / s) + q / r * (Q / s))) := by
  have e : p / r * (P / s) + q / r * (Q / s) = (p * P + q * Q) / (r * s) := by
    field_simp
  have hcs := (abs_le.1 (cs_bound p q P Q r s hr.le hs.le hr2 hs2)).2
  have : (p * P + q * Q) / (r * s) ≤ 1 := by
    rw [div_le_one (mul_pos hr hs)]; exact hcs
  rw [e]; apply mul_nonneg (by positivity); linarith

theorem separation_D (V : ℝ) (hx hy x y u v : ℝ → ℝ) (t : ℝ) (hV : 0 ≤ V)
    (A : targetAt V hx hy x y t) (B : targetAt V hx hy u v t) :
    HasDerivAt (distSq x y u v) (sepRate V hx hy x y u v t) t ∧
      0 ≤ sepRate V hx hy x y u v t := by
  obtain ⟨hr, dx, dy⟩ := A
  obtain ⟨hs, du, dv⟩ := B
  have hr2 := range_sq (x t - hx t) (y t - hy t)
  have hs2 := range_sq (u t - hx t) (v t - hy t)
  simp only [norm2] at hr2 hs2
  constructor
  · have h := norm2_D _ _ _ _ _ (dx.sub du) (dy.sub dv)
    simp only [Pi.sub_apply] at h
    have e := sep_identity V (x t - hx t) (y t - hy t) (u t - hx t) (v t - hy t)
      _ _ hr hs hr2 hs2
    unfold sepRate distSq
    convert h using 1
    rw [← e]; ring
  · exact sep_nonneg V _ _ _ _ _ _ hV hr hs hr2 hs2

theorem separation (V : ℝ) (hx hy x y u v : ℝ → ℝ) (a b : ℝ) (hV : 0 ≤ V) (ab : a ≤ b)
    (A : ∀ t, a < t ∧ t < b → targetAt V hx hy x y t)
    (B : ∀ t, a < t ∧ t < b → targetAt V hx hy u v t)
    (C : ∀ t, a ≤ t ∧ t ≤ b → ContinuousAt (distSq x y u v) t) :
    distSq x y u v a ≤ distSq x y u v b := by
  rcases ab.lt_or_eq with ab | rfl
  · obtain ⟨t, ht, e⟩ := interval_slope _ _ a b ab C
      (fun t h => (separation_D V hx hy x y u v t hV (A t h) (B t h)).1)
    have := (separation_D V hx hy x y u v t hV (A t ht) (B t ht)).2
    nlinarith
  · exact le_rfl

end Snitch
end
