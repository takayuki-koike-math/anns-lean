module

public import ANNSUedaBridge.ClosedSteinFamily
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # ANNS IV.2.17. Checking completeness on a basis -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

theorem complete_of_map (J : DefiningIdeal R) (e : IsIso (FormalSpace.ambientHom J)) :
    CompleteOn J J.support := fun B =>
  (ConcreteCategory.isIso_iff_bijective ((FormalSpace.ambientHom J).app (op B))).mp inferInstance

theorem complete_iff_iso (J : DefiningIdeal R) (s : J.support = Set.univ) :
    CompleteOn J J.support ↔ IsIso (FormalSpace.inclusionMap J) := by
  refine ⟨fun h => h.complete s, fun h => ?_⟩
  let : IsIso (FormalSpace.map J) := LocRingSpC.forget.map_isIso (FormalSpace.inclusionMap J)
  let f : (FormalSpace.space J).toPresheafedSpace ⟶ R.space.toPresheafedSpace :=
    (FormalSpace.map J).toHom
  let : IsIso f := (LocallyRingedSpace.forgetToSheafedSpace ⋙
    SheafedSpace.forgetToPresheafedSpace).map_isIso (FormalSpace.map J)
  exact complete_of_map J (PresheafedSpace.c_isIso_of_iso f)

theorem complete_on_basis (J : DefiningIdeal R)
    (a : ∀ (p : R.space) (B : Opens R.space), p ∈ B →
      ∃ A : Opens R.space, p ∈ A ∧ A ≤ B ∧
        Bijective (Model.restrictAnalytic J J.support A)) : CompleteOn J J.support := by
  let D := {A : Opens R.space // Bijective (Model.restrictAnalytic J J.support A)}
  let b : D → Opens R.space := Subtype.val
  have k : Opens.IsBasis (range b) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro B p hp
    obtain ⟨A,hA,i,u⟩ := a p B hp
    exact ⟨A,⟨⟨A,u⟩,rfl⟩,hA,i⟩
  let f : R.space.sheaf ⟶ FormalSpace.direct J := ObjectProperty.homMk (FormalSpace.ambientHom J)
  have w : IsIso f := TopCat.Sheaf.isIso_iff_isIso_basis k fun i =>
    (ConcreteCategory.isIso_iff_bijective (f.hom.app (op (b i)))).mpr i.property
  exact complete_of_map J ((TopCat.Sheaf.forget CommRingCat _).map_isIso f)


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
