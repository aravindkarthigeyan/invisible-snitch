/-
Statement-level port of the top of the Coq development:
`Main.v` (input class and target), `Consequences.v` (`ExactBy`),
`Capture.v` (`exact_capture`) and `Directions.v` (`all_directions`).

Every `sorry` below is a theorem that is fully proved in Coq and not yet
ported.  `#print axioms` at the bottom lists `sorryAx` until the port is
complete.
-/
import Snitch.Uniqueness

noncomputable section
namespace Snitch

/-- `RationalArc.Corder`: `n` derivatives on the open interval `(0,1)`. -/
def Corder : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ t, 0 < t ∧ t < 1 → ContinuousAt f t
  | n + 1, f => (∀ t, 0 < t ∧ t < 1 → ContinuousAt f t) ∧
      ∃ g : ℝ → ℝ, (∀ t, 0 < t ∧ t < 1 → HasDerivAt f (g t) t) ∧ Corder n g

def RegularParam (l r : ℝ) (P : Path) : Prop :=
  (∀ n, Corder n (X P) ∧ Corder n (Y P)) ∧
  (∀ a, l ≤ a ∧ a ≤ r → ∃ u v, Velocity P a u v ∧ 0 < u * u + v * v)

def IsArc (l r : ℝ) (P : Path) : Prop :=
  ∀ a b, l ≤ a ∧ a ≤ r → l ≤ b ∧ b ≤ r → P a = P b → a = b

def IsLoop (l r : ℝ) (P : Path) : Prop :=
  (∀ a b, l ≤ a ∧ a < r → l ≤ b ∧ b < r → P a = P b → a = b) ∧
  (∀ a, 0 < a → a + (r - l) < 1 → P (a + (r - l)) = P a)

def Component (C : Family) : Prop :=
  ∃ (P : Path) (l r : ℝ),
    0 < l ∧ l < r ∧ r < 1 ∧ RegularParam l r P ∧
    (IsArc l r P ∨ IsLoop l r P) ∧
    (∀ x, C x ↔ ∃ a, (l ≤ a ∧ a ≤ r) ∧ x = P a)

/-- Finite disjoint unions of smooth compact arcs and loops avoiding the origin. -/
inductive FamilyOfCurves : Family → Prop
  | empty_curves (C : Family) : (∀ x, ¬ C x) → FamilyOfCurves C
  | add_curve (A B C : Family) :
      Component A → ¬ A origin → FamilyOfCurves B →
      (∀ x, A x → ¬ B x) → (∀ x, C x ↔ A x ∨ B x) → FamilyOfCurves C

def SmoothCurves : Prop :=
  ∀ (C : Family) (v : ℝ), FamilyOfCurves C → 0 < v ∧ v < 1 → Wins v C

/-- `Consequences.ExactBy`: one pursuer, one deadline, a first-hit witness for
every label, uniqueness of the hit time, and no evasion through it. -/
def ExactBy (v : ℝ) (C : Family) (T : ℝ) : Prop :=
  ∃ H : Path, Admissible H T ∧ ∀ x, C x →
    ∃ S b, b ≤ T ∧ FirstHit v H S x b ∧
      (∀ U c, c ≤ T → FirstHit v H U x c → c = b) ∧
      (∀ U : Path, U 0 = x →
        (∀ t, 0 ≤ t ∧ t ≤ b → ContinuousAt' U t) →
        (∀ t, 0 < t ∧ t < b → Outward v H U t) →
        ¬ (∀ t, 0 ≤ t ∧ t ≤ b → U t ≠ H t))

/-- `Capture.smooth_curves` (proved in Coq). -/
theorem smooth_curves : SmoothCurves := by
  sorry

/-- `Consequences.exact_by`: fully ported, via `Uniqueness`. -/
theorem exact_by (v : ℝ) (C : Family) (T : ℝ) (hv : 0 ≤ v)
    (win : WinsWithin v C T) : ExactBy v C T := by
  obtain ⟨H, ha, w⟩ := win
  refine ⟨H, ha, fun x hx => ?_⟩
  obtain ⟨S, b, hb, hit⟩ := w x hx
  exact ⟨S, b, hb, hit, fun U c hc h => (unique_hit_time v H S U x T b c hv ha hb hc hit h).symm,
    fun U => cannot_avoid_hit v H S U x T b hv ha hb hit⟩

/-- `Main.ForcedBy` and `witness_forces_contact`: fully ported. -/
def ForcedBy (v : ℝ) (C : Family) (T : ℝ) : Prop :=
  ∃ H : Path, Admissible H T ∧
    ∀ x, C x → ∀ U : Path, U 0 = x →
      (∀ t, 0 ≤ t ∧ t ≤ T → ContinuousAt' U t) →
      (∀ t, 0 < t ∧ t < T → Outward v H U t) →
      ¬ (∀ t, 0 ≤ t ∧ t ≤ T → U t ≠ H t)

theorem witness_forces_contact (v : ℝ) (C : Family) (T : ℝ) (hv : 0 ≤ v)
    (win : WinsWithin v C T) : ForcedBy v C T := by
  obtain ⟨H, ha, hc⟩ := win
  refine ⟨H, ha, fun x hx U hu cu du miss => ?_⟩
  obtain ⟨S, b, hb, hit⟩ := hc x hx
  exact cannot_avoid_hit v H S U x T b hv ha hb hit hu
    (fun t ht => cu t ⟨ht.1, ht.2.trans hb⟩) (fun t ht => du t ⟨ht.1, ht.2.trans_le hb⟩)
    (fun t ht => miss t ⟨ht.1, ht.2.trans hb⟩)

/-- `Capture.exact_capture`: the main theorem. -/
theorem exact_capture (C : Family) (v : ℝ) (family : FamilyOfCurves C)
    (speed : 0 < v ∧ v < 1) : ∃ T : ℝ, ExactBy v C T := by
  obtain ⟨T, win⟩ := smooth_curves C v family speed
  exact ⟨T, exact_by v C T speed.1.le win⟩

/-- `Directions.all_directions`: the original circle game, stated with
coordinates, `sqrt`, `cos`, `sin` and derivatives only. -/
theorem all_directions (d v : ℝ) (hd : 0 < d) (hv : 0 < v ∧ v < 1) :
    ∃ (T : ℝ) (H : ℝ → ℝ × ℝ), 0 ≤ T ∧ H 0 = (0, 0) ∧
      (∀ s t, 0 ≤ s ∧ s ≤ t → t ≤ T →
        ((H t).1 - (H s).1) ^ 2 + ((H t).2 - (H s).2) ^ 2 ≤ (t - s) ^ 2) ∧
      ∀ a : ℝ, ∃ (S : ℝ → ℝ × ℝ) (b : ℝ), (0 < b ∧ b ≤ T) ∧
        S 0 = (d * Real.cos a, d * Real.sin a) ∧ S b = H b ∧
        (∀ t, 0 ≤ t ∧ t < b → S t ≠ H t) ∧
        (∀ t, 0 ≤ t ∧ t ≤ b → ContinuousAt (fun u => (S u).1) t ∧
                                ContinuousAt (fun u => (S u).2) t) ∧
        (∀ t, 0 < t ∧ t < b →
          let x := (S t).1 - (H t).1
          let y := (S t).2 - (H t).2
          let r := Real.sqrt (x * x + y * y)
          0 < r ∧ HasDerivAt (fun u => (S u).1) (v * x / r) t ∧
                  HasDerivAt (fun u => (S u).2) (v * y / r) t) := by
  sorry

end Snitch
end

#print axioms Snitch.exact_by
#print axioms Snitch.witness_forces_contact
#print axioms Snitch.exact_capture
