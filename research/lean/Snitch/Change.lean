import Snitch.ShortRetreat

noncomputable section
namespace Snitch.Change

open Real
variable {t L h C x s : ℝ}

def G (L t : ℝ) := (t - 1/(L*t))/4
def slope (L t : ℝ) := (1 + 1/(L*t^2))/4
def crossRatio (L t : ℝ) := (L*t^2-1)/(L*t^2+1)
def cubicFlow (x s : ℝ) := x / √(1-s*x^2)

lemma change_derivative (hL : 0 < L) (ht : 0 < t) :
    HasDerivAt (G L) (slope L t) t := by
  unfold G slope
  have h := (hasDerivAt_id' t).const_mul L
  convert ((hasDerivAt_id' t).sub ((hasDerivAt_const t (1:ℝ)).div h
    (mul_pos hL ht).ne')).div_const 4 using 1
  field_simp
  ring

theorem cubic_solution (hp : 0 < 1-s*x^2) :
    HasDerivAt (cubicFlow x) ((cubicFlow x s)^3/2) s := by
  have h := ((hasDerivAt_id' s).mul_const (x^2)).const_sub 1
  have hs := Real.sqrt_pos_of_pos hp
  unfold cubicFlow
  convert (hasDerivAt_const s x).div (h.sqrt hp.ne') hs.ne' using 1
  field_simp
  ring

lemma ratio_gap (hL : 0 < L) (ht : 0 < t) :
    1-(crossRatio L t)^2 = 4*L*t^2/(L*t^2+1)^2 := by
  unfold crossRatio
  have : 0 < L*t^2+1 := by positivity
  field_simp
  ring

theorem cubic_terminal (hL : 0 < L) (ht : 0 < t) :
    cubicFlow (crossRatio L t) 1 = 2*√L*G L t := by
  have hs := Real.sqrt_pos_of_pos hL
  have hD : 0 < L*t^2+1 := by positivity
  have hx : √(1-(crossRatio L t)^2) = 2*√L*t/(L*t^2+1) := by
    rw [ratio_gap hL ht, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt hL.le]
  rw [cubicFlow, one_mul, hx, crossRatio, G]
  field_simp
  rw [Real.sq_sqrt hL.le]
  ring

lemma log_squared (hh : 0 < h) (hh' : h ≤ 4) :
    h * (1+log (4/h))^2 ≤ 16 := by
  let y := √(4/h)
  have h1 : 1 ≤ 4/h := (le_div_iff₀ hh).mpr (by linarith)
  have hy : 0 < y := by unfold y; positivity
  have hy2 : y^2 = 4/h := Real.sq_sqrt (by positivity)
  have hn := log_nonneg h1
  have he : log (4/h) = 2*log y := by rw [←hy2, log_pow]; norm_num
  have hu : 1+log (4/h) ≤ 2*y := by linarith [Real.log_le_sub_one_of_pos hy]
  have hw := pow_le_pow_left₀ (by linarith) hu 2
  have hr : h*y^2 = 4 := by rw [hy2,mul_div_cancel₀ _ hh.ne']
  linarith [mul_le_mul_of_nonneg_left hw hh.le]

/-- The uniform 1/L width gain in (22.5) with explicit dependence on
the incoming real bounds. -/
theorem width (hL : 0 < L) (ht : 0 < t) (hC : 0 ≤ C)
    (hh : 0 < h) (hh' : h ≤ 4)
    (hcase : L*h ≤ C ∨ L*t ≤ C*(1+log (4/h))) :
    1/(4*(1+C+16*C^2)*L) ≤ slope L t / (L*(1+L*h)) := by
  have hd : 0 < L*t^2 := by positivity
  have hv : 0 < 1+C+16*C^2 := by positivity
  have hz : 0 < 1+L*h := by positivity
  have hb : L*h*(L*t^2) ≤ C*(L*t^2) + 16*C^2 := by
    rcases hcase with h | h'
    · linarith [mul_le_mul_of_nonneg_right h hd.le, sq_nonneg C]
    · have hw := pow_le_pow_left₀ (mul_pos hL ht).le h' 2
      linarith [mul_le_mul_of_nonneg_left hw hh.le,
        mul_le_mul_of_nonneg_left (log_squared hh hh') (sq_nonneg C), mul_nonneg hC hd.le]
  unfold slope
  field_simp
  nlinarith [mul_nonneg (sq_nonneg C) hd.le, sq_nonneg C]

end Snitch.Change
