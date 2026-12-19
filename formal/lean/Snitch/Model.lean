/-
Port of `formal/coq/Model.v`.

The definitions are kept literally: points are real pairs, distances are
written with the explicit Euclidean `length2`/`sqdist` (never Mathlib's
`‖·‖` on `ℝ × ℝ`, which is the sup norm), continuity and derivatives are
componentwise.  `derivable_pt_lim f t d` becomes `HasDerivAt f d t` and
`continuity_pt f t` becomes `ContinuousAt f t`.
-/
import Mathlib

noncomputable section
namespace Snitch

abbrev Point := ℝ × ℝ
abbrev Path := ℝ → Point
abbrev Family := Point → Prop

/-- First coordinate of a path. -/
def X (F : Path) (t : ℝ) : ℝ := (F t).1
/-- Second coordinate of a path. -/
def Y (F : Path) (t : ℝ) : ℝ := (F t).2

def origin : Point := (0, 0)
def length2 (x y : ℝ) : ℝ := x * x + y * y
def length (x y : ℝ) : ℝ := Real.sqrt (length2 x y)
def sqdist (A B : Point) : ℝ := length2 (A.1 - B.1) (A.2 - B.2)

def ContinuousAt' (F : Path) (t : ℝ) : Prop :=
  ContinuousAt (X F) t ∧ ContinuousAt (Y F) t

def Velocity (F : Path) (t dx dy : ℝ) : Prop :=
  HasDerivAt (X F) dx t ∧ HasDerivAt (Y F) dy t

def Admissible (H : Path) (T : ℝ) : Prop :=
  H 0 = origin ∧ 0 ≤ T ∧
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → sqdist (H t) (H s) ≤ (t - s) ^ 2

def Outward (v : ℝ) (H S : Path) (t : ℝ) : Prop :=
  let x := X S t - X H t
  let y := Y S t - Y H t
  Velocity S t (v * x / length x y) (v * y / length x y)

def FirstHit (v : ℝ) (H S : Path) (x : Point) (b : ℝ) : Prop :=
  S 0 = x ∧ 0 ≤ b ∧
  (∀ t, 0 ≤ t ∧ t ≤ b → ContinuousAt' S t) ∧
  (∀ t, 0 ≤ t ∧ t < b → S t ≠ H t) ∧
  (∀ t, 0 < t ∧ t < b → Outward v H S t) ∧
  S b = H b

def WinsWithin (v : ℝ) (C : Family) (T : ℝ) : Prop :=
  ∃ H : Path, Admissible H T ∧
    ∀ x, C x → ∃ (S : Path) (b : ℝ), b ≤ T ∧ FirstHit v H S x b

def Wins (v : ℝ) (C : Family) : Prop := ∃ T : ℝ, WinsWithin v C T

def Graph (f : ℝ → ℝ) : Family :=
  fun x => ∃ z, (0 ≤ z ∧ z ≤ 1) ∧ x = (z, f z)

theorem cont_d (f : ℝ → ℝ) (t d : ℝ) (h : HasDerivAt f d t) : ContinuousAt f t :=
  h.continuousAt

theorem origin_hit (v : ℝ) (H : Path) (h : H 0 = origin) :
    FirstHit v H (fun _ => origin) origin 0 := by
  refine ⟨rfl, le_rfl, ?_, ?_, ?_, h.symm⟩
  · intro t _; exact ⟨continuousAt_const, continuousAt_const⟩
  · intro t ht; exact absurd ht.2 (not_lt.2 ht.1)
  · intro t ht; exact absurd ht.2 (not_lt.2 ht.1.le)

end Snitch
end
