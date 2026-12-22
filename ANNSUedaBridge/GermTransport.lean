module

public import ANNSUedaBridge.GermRepresent

/-! # ANNS IV.6.8. Transport of representatives through an isomorphism of coefficient sheaves. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext
variable {Y : Type} [TopologicalSpace Y]
    {E B : Y → Type} [∀ p, AddCommGroup (E p)] [∀ p, AddCommGroup (B p)]
    {I J K : Type}

variable {P : Coeff E} {Q : Coeff B} {U : I → Opens Y}

namespace Coeff

def cohomologyIso (e : P.sheaf ≅ Q.sheaf) : P.HOne ≃+ Q.HOne where
  toFun := Sheaf.H.map e.hom 1
  invFun := Sheaf.H.map e.inv 1
  left_inv x := by rw [← Sheaf.H.map_comp_apply,e.hom_inv_id,Sheaf.H.map_id_apply]
  right_inv x := by rw [← Sheaf.H.map_comp_apply,e.inv_hom_id,Sheaf.H.map_id_apply]
  map_add' := map_add _

end Coeff

namespace Cycle
variable (c : Cycle P U) (φ : P.sheaf ⟶ Q.sheaf)

def push : Cycle Q U :=
  ofClosed (cm U φ 1 c.edges) (by rw [d_cm,c.closed,map_zero]) c.total

theorem push_edges : (c.push φ).edges = cm U φ 1 c.edges :=
  edges_ofClosed _ _ _

theorem push_class :
    (c.push φ).cohomology = Sheaf.H.map φ 1 c.cohomology := by
  unfold cohomology
  rw [← kappa_natural,cl_cm]
  exact congrArg (kappa Q.sheaf 1 c.total) (cl_eq_mk _ _ _ _ (c.push_edges φ))

theorem cancel_push (e : P.sheaf ≅ Q.sheaf) :
    cm U e.inv 1 (c.push e.hom).edges = c.edges := by
  rw [push_edges,cm_comp,e.hom_inv_id,cm_id]

end Cycle

end
end ANNS.ChapterIV.GermCohomology
