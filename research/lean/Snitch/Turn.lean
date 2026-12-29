import Snitch.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

noncomputable section
namespace Snitch.Turn

open Real

/-- The chord's sine is smaller than the normalized radial gap formula
alone would predict. The term subtracted here matters at antipodality. -/
theorem cosine_correction {c p d z s : ℝ}
    (hc : c = p+d*(1-p^2)/2) (hz : z = 1-p*d) (hs : s^2+c^2=1) :
    s^2 = (1-p^2)*(z-d^2*(1-p^2)/4) ∧ s^2 ≤ z*(1-p^2) := by
  have h : s^2 = (1-p^2)*(z-d^2*(1-p^2)/4) := by
    rw [hc] at hs
    rw [hz]
    linarith
  exact ⟨h,by linarith [sq_nonneg (d*(1-p^2))]⟩

lemma norm_linear {a b u z L : ℝ} (h : u^2+z^2 ≤ 1)
    (hL : 0 ≤ L) (hc : a^2+b^2 ≤ L^2) :
    0 ≤ L+a*u+b*z := by
  have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ a^2+b^2 by positivity)
  have hp : (a*u+b*z)^2 ≤ L^2 := by linarith [sq_nonneg (a*z-b*u)]
  nlinarith

/-- Elimination of the entire closed velocity disk in (23.9).
The two direction cosines supplied as d₁,d₂ are t₀ s / h and b₀ / h. -/
theorem eliminate_velocity {d₁ d₂ u z k L N a : ℝ} (hd : d₁^2+d₂^2 = 1)
    (hu : u^2+z^2 ≤ 1) (hk : k = d₁*u+d₂*z)
    (hL : 0 ≤ L) (hc : a^2+N^2+2*N*d₂*a ≤ L^2) :
    0 ≤ L+N*k+a*z := by
  have he : (N*d₁)^2+(N*d₂+a)^2 ≤ L^2 := by
    linarith [congrArg (fun x => N^2*x) hd]
  rw [hk]
  linarith [norm_linear hu hL he]

/-- Replacing the square in the penalty by the secant used by the
two-dimensional verifier. -/
lemma secant {h k p c : ℝ} (hc : h*c = p) (hk : k^2 ≤ 1) :
    (h*k-p)^2 ≤ h^2*(1+c^2-2*c*k) := by
  rw [←hc]
  linarith [mul_le_mul_of_nonneg_left hk (sq_nonneg h)]

/-- All closed inequality tests used for one of the three penalties.
The penalty supplied here is already divided by sin² beta. -/
theorem scalar_from_test {u z d₁ d₂ k h p c Q w r a b N L m pen : ℝ}
    (hd : d₁^2+d₂^2 = 1) (hu : u^2+z^2 ≤ 1) (hk : k = d₁*u+d₂*z)
    (hc : h*c = p) (hb : 0 ≤ b) (hh : 0 < h)
    (hp : pen ≤ w-(a-r)*(h*k-p)+b*((h*k-p)^2/h^2))
    (hn : N = a*h+2*b*c) (hl : L = Q-a*p-w-b*(1+c^2))
    (hL : 0 ≤ L) (hsq : m^2+N^2+2*N*d₂*m ≤ L^2) :
    0 ≤ Q+m*z+r*(h*k-p)-pen := by
  have hk2 : k^2 ≤ 1 := by
    rw [hk]
    linarith [sq_nonneg (d₁*z-d₂*u), congrArg (fun x => x*(u^2+z^2)) hd]
  have he := eliminate_velocity hd hu hk hL hsq
  rw [hl,hn] at he
  have hu' : (h*k-p)^2/h^2 ≤ 1+c^2-2*c*k := by
    rw [div_le_iff₀ (by positivity : 0 < h^2), mul_comm _ (h^2)]
    exact secant hc hk2
  linarith [mul_le_mul_of_nonneg_left hu' hb]

/-- Square completion at every instant before the witness is caught. -/
theorem before_switch {m Y z A J a P : ℝ}
    (ha : 0 < A) (hm : 0 < m) (hz : 0 ≤ z)
    (hd : A*m*(1+z)/2*Y^2 ≤ J)
    (hp : a^2 ≤ 2*A*m*(1+z)*P) :
    -P ≤ J-a*Y := by
  have ht : 0 < A*m*(1+z) := by positivity
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_left hd ht.le, sq_nonneg (A*m*(1+z)*Y-a)]

/-- The corresponding bound on excess closing cost after the witness
has been caught. -/
theorem after_switch {z u r m f : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hd : u^2+z^2 ≤ 1) :
    m*f*z-m*f^2/(2*r) ≤ r*m*(1-u) := by
  have hu : z^2 ≤ 2*(1-u) := by nlinarith [sq_nonneg (1-u)]
  field_simp
  linarith [sq_nonneg (r*z-f), hu, mul_le_mul_of_nonneg_left hu (sq_nonneg r)]

/-- Pricing the shorter prefix ending at the last low witness,
equation (23.14). The observations may have skipped levels. -/
lemma witness {a ak M Y F L d E A : ℝ}
    (hp : Y+(1+F)*(L-d) ≤ ak)
    (ha : a = M+(1+F)*(L-d)+E*d)
    (hA : M-Y ≤ A) : a-ak-A ≤ E*d := by
  linarith

/-- A finite version of the contradiction at the end of round 23.
The statement leaves slack for approximating points of the closed
time set by actual hit times. -/
theorem normalized {x W e F : ℝ}
    (hx : 1 ≤ x) (he : 0 ≤ e) (hF : 61336/10000 ≤ F) (hw : F ≤ W)
    (h₁ : 6529/1000-15/1000*(71336/10000*(x-1)+e) ≤ W)
    (h₂ : 716/100-7/100*(71336/10000*(x-1)+e) ≤ W)
    (h₃ : W+e ≤ 71336/10000-1135/10000*x) :
    e ≤ 499/1000 ∧ W ≤ 698/100 ∧ e+5*log (W/F) ≤ 71/100 := by
  have hf : 0 < F := by linarith
  have hh : 0 < W := hf.trans_le hw
  have hl : log (W/F) ≤ W/F-1 := log_le_sub_one_of_pos (div_pos hh hf)
  have hq : W/F-1 ≤ 41/250*(W-61336/10000) := by
    rw [←div_self hf.ne']
    rw [←sub_div,div_le_iff₀ hf]
    nlinarith [mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr (hF.trans hw))]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem contradiction {x W e F : ℝ}
    (hx : 1 ≤ x) (he : 0 ≤ e) (hF : 61336/10000 ≤ F) (hw : F ≤ W)
    (h₁ : 6529/1000-15/1000*(71336/10000*(x-1)+e) ≤ W)
    (h₂ : 716/100-7/100*(71336/10000*(x-1)+e) ≤ W)
    (turn : e ≤ 499/1000 → W ≤ 698/100 → 73/100 ≤ e+5*log (W/F)) :
    71336/10000-1135/10000*x < W+e := by
  by_contra! h
  obtain ⟨ha,hb,hc⟩ := normalized hx he hF hw h₁ h₂ h
  linarith [turn ha hb]

/-- The normalized contradiction expressed in the original units. -/
theorem final_charge {a b M L d F : ℝ}
    (hd : 0 < d) (hl : d ≤ L) (hm : L ≤ M)
    (hF : 61336/10000 ≤ F) (hw : F*d ≤ b-a)
    (ha : M + (1+61336/10000)*(L-d) ≤ a)
    (h₁ : 6529/1000*d-15/1000*(a-M) ≤ b-a)
    (h₂ : 716/100*d-7/100*(a-M) ≤ b-a)
    (turn :
      let e := (a-M-(1+61336/10000)*(L-d))/d
      e ≤ 499/1000 → (b-a)/d ≤ 698/100 →
      73/100 ≤ e+5*log (((b-a)/d)/F)) :
    80201/10000*L < b := by
  let e := (a-M-(1+61336/10000)*(L-d))/d
  have hx : 1 ≤ L/d := (le_div_iff₀ hd).mpr (by linarith)
  have he : 0 ≤ e := div_nonneg (by linarith) hd.le
  have hh : F ≤ (b-a)/d := (le_div_iff₀ hd).mpr hw
  have hp : 71336/10000*(L/d-1)+e = (a-M)/d := by
    unfold e
    field_simp
    ring
  have hh₁ : 6529/1000-15/1000*(71336/10000*(L/d-1)+e) ≤ (b-a)/d := by
    rw [hp]
    field_simp
    linarith
  have hh₂ : 716/100-7/100*(71336/10000*(L/d-1)+e) ≤ (b-a)/d := by
    rw [hp]
    field_simp
    linarith
  have ht := contradiction hx he hF hh hh₁ hh₂ turn
  unfold e at ht
  field_simp at ht
  linarith

end Snitch.Turn
