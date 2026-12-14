module

public import ANNS.ChapterI.CircleDeRhamCohomology

/-! # Vanishing of the higher native de Rham groups of the circle

This is vanishing of the actual form spaces, followed by their kernel/image
quotients, rather than a dimension formula imported from singular homology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.CircleForms
open ManifoldSimplexCurrents ManifoldExteriorDerivative
local instance : Fact (0 < 2*Real.pi) := ⟨CircleSobolev.circle_period_pos⟩

theorem higher_forms_subsingleton (A : Centers) (p : ℕ) :
    Subsingleton (SmoothForms (m := p+2) A) :=
  ⟨fun η θ ↦ (higher_form_eq_zero A p η).trans (higher_form_eq_zero A p θ).symm⟩

theorem higherDeRham_subsingleton (A : Centers) (p : ℕ) :
    Subsingleton (ManifoldDeRham.PositiveCohomology A (p+1)) := by
  let : Subsingleton (SmoothForms (m := (p+1)+1) A) := higher_forms_subsingleton A p
  unfold ManifoldDeRham.PositiveCohomology TopologicalCohomology.Cohomology
  infer_instance

end ANNS.CircleForms
