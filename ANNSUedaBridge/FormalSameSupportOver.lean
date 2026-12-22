module

public import ANNSUedaBridge.FormalSameSupportAnalytic

/-! # ANNS IV.2.23. The canonical comparison commutes with the ambient morphisms -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Support

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J D : DefiningIdeal R}
    {m n : ℕ}

variable (r : IsComplexSpace R) (hj : J.IsCoherent) (hd : D.IsCoherent)
    (e : J.support = D.support)

theorem hom_over : (iso r hj hd e).hom ≫ inclusionMap D = inclusionMap J := by
  let f := (iso r hj hd e).hom ≫ inclusionMap D
  refine maps_equal (f:=f) (g:=inclusionMap J) (fun _ => rfl) ?_
  intro p
  apply RingHom.ext
  intro a
  obtain ⟨B,h,t,rfl⟩ := R.space.presheaf.exists_germ_eq a
  have g := PresheafedSpace.stalkMap_germ_apply f.val.toHom B p h t
  have k := PresheafedSpace.stalkMap_germ_apply (inclusionMap J).val.toHom B p h t
  exact g.trans ((congrArg ((space J).presheaf.germ (J.pre B) p h)
    (ringedIso_app r hj hd e B t)).trans k.symm)

theorem inv_over : (iso r hj hd e).inv ≫ inclusionMap J = inclusionMap D := by
  rw [← hom_over r hj hd e,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

/-- Proposition IV.2.23 in the full subcategory of formal complex spaces. -/
def formalComparison : asFormal r hj ≅ asFormal r hd :=
  Intrinsic.definition_2_11.preimageIso (iso r hj hd e)

theorem formalComparison_over :
    (formalComparison r hj hd e).hom.hom ≫ inclusionMap D = inclusionMap J :=
  hom_over r hj hd e

end FormalPrinciple.Change.FormalSpace.Support
end
end ANNS.ChapterIV.JetTopology
