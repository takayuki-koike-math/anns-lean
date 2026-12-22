module

public import ANNSUedaBridge.FormalSpaceResidue
public import ANNS.ChapterII.RingedReconstructIso

/-! # ANNS IV.2.18. The completion morphism is an isomorphism for a full support exactly when all analytic entry maps are -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

variable (J)

def fullCenter (u : J.support = Set.univ) : J.base ≃ₜ R.space where
  toFun := J.j
  invFun := fun x => ⟨x,u.ge (mem_univ x)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

theorem isIso_criterion (u : J.support = Set.univ) :
    IsIso (inclusionMap J) ↔ ∀ p : J.base, Bijective (Model.entry J p) := by
  constructor
  · intro h p
    have : IsIso (map J) := LocRingSpC.forget.map_isIso (inclusionMap J)
    have b := (ConcreteCategory.isIso_iff_bijective ((map J).stalkMap p)).mp inferInstance
    exact (show ((map J).stalkMap p).hom = Model.entry J p from ambient_stalk J p) ▸
      (show Bijective ((map J).stalkMap p).hom from b)
  intro a
  have : ∀ p : space J, IsIso ((map J).stalkMap p) := by
    intro p
    rw [ConcreteCategory.isIso_iff_bijective]
    change Bijective ((map J).stalkMap p).hom
    rw [show ((map J).stalkMap p).hom = Model.entry J p from ambient_stalk J p]
    exact a p
  have : LocallyRingedSpace.IsOpenImmersion (map J) :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ (fullCenter J u).isOpenEmbedding
  have : Epi (map J).base := (TopCat.epi_iff_surjective _).mpr (fullCenter J u).surjective
  have : IsIso (map J) := LocallyRingedSpace.IsOpenImmersion.to_iso _
  exact (LocRingSpC.isoOfCompatible (X:=object J) (Y:=R) (asIso (map J)) (inclusionMap J).property).isIso_hom

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
