import Mathlib.Topology.Compactness.Compact

/-! Fixed deadline. Path compactness and closedness of the capture relation
in each variable are hypotheses, supplied by the pursuit argument on paper. -/
open Set
namespace Snitch.Deadline
variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
  (hit : X → A → Prop)

omit [TopologicalSpace X] in theorem dense_iff (x : X) {D : Set A} (hd : Dense D)
    (hc : IsClosed {a | hit x a}) :
    (∀ a ∈ D, hit x a) ↔ ∀ a, hit x a := by
  constructor
  · intro h a
    exact closure_minimal (show D ⊆ {a | hit x a} from h) hc (hd a)
  · exact fun h a _ => h a

omit [TopologicalSpace A] in theorem finite_iff {K : Set X} (hk : IsCompact K)
    (hc : ∀ a, IsClosed {x | hit x a}) :
    (∀ F : Finset A, ∃ x ∈ K, ∀ a ∈ F, hit x a) ↔
    ∃ x ∈ K, ∀ a, hit x a := by
  constructor
  · intro h
    have hfin : ∀ F : Finset A, (K ∩ ⋂ a ∈ F, {x | hit x a}).Nonempty := by
      intro F
      obtain ⟨x, hx, hh⟩ := h F
      exact ⟨x, hx, mem_iInter₂.mpr hh⟩
    obtain ⟨x, hx, hh⟩ := hk.inter_iInter_nonempty _ hc hfin
    exact ⟨x, hx, mem_iInter.mp hh⟩
  · rintro ⟨x, hx, hh⟩ F
    exact ⟨x, hx, fun a _ => hh a⟩
end Snitch.Deadline
