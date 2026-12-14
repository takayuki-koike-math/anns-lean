module

public import ANNS.ChapterI.OpenChartDomains
public import Mathlib.Topology.Homotopy.Contractible

/-! # The actual homeomorphism on a chart's target open subset -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set TopologicalSpace

namespace ANNS.OpenChartDomains

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (χ : OpenPartialHomeomorph M E) (V : Opens E) (hV : (V : Set E) ⊆ χ.target)

def preimageHomeomorph : preimage χ V ≃ₜ V where
  toFun x := ⟨χ x.val,x.property.2⟩
  invFun y := ⟨χ.symm y.val,χ.map_target (hV y.property),by
    change χ (χ.symm y.val) ∈ V
    rw [χ.right_inv (hV y.property)]
    exact y.property⟩
  left_inv x := Subtype.ext (χ.left_inv x.property.1)
  right_inv y := Subtype.ext (χ.right_inv (hV y.property))
  continuous_toFun := Continuous.subtype_mk
    (χ.continuousOn.comp_continuous continuous_subtypeVal (fun x ↦ x.property.1)) _
  continuous_invFun := Continuous.subtype_mk
    (χ.continuousOn_symm.comp_continuous continuous_subtypeVal (fun y ↦ hV y.property)) _

include hV in
theorem preimage_contractible [ContractibleSpace V] : ContractibleSpace (preimage χ V) :=
  (preimageHomeomorph χ V hV).contractibleSpace

end ANNS.OpenChartDomains
