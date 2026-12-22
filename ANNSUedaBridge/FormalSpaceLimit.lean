module

public import ANNSUedaBridge.FormalSpaceCategory
public import ANNSUedaBridge.FiniteJetStalkPreservation
public import ANNS.ChapterIII.InverseImageCriterion

/-! # ANNS IV.2.18. The natural homomorphism to the limit of the intrinsic structure sheaves -/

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

/-- The source is the original structure sheaf on the support. -/
def comparison :
    (TopCat.Sheaf.pullback CommRingCat J.j).obj R.space.sheaf ⟶
      Model.completed J J.support :=
  adjointSharp (ambient J)

theorem comparison_criterion :
    IsIso (comparison J) ↔ ∀ p : J.base, Bijective (Model.entry J p) := by
  unfold comparison
  rw [inverse_image_criterion]
  refine forall_congr' fun p => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  change Bijective ((ambient J).hom.stalkMap p).hom ↔ _
  rw [ambient_stalk]
  exact Iff.rfl

open CategoryTheory.Limits
def naturalComparison :
    (TopCat.Sheaf.pullback CommRingCat J.j).obj R.space.sheaf ⟶
      limit (diagram J J.support) :=
  comparison J ≫ (completionIso J J.support).hom

theorem comparison_projection (n : ℕ) :
    naturalComparison J ≫ limit.π (diagram J J.support) (op n) =
      comparison J ≫ projection J J.support n := by
  rw [naturalComparison,Category.assoc]
  exact congrArg (fun f => comparison J ≫ f)
    (limit.lift_π (cone J J.support) (op n))

theorem comparison_iso_iff (u : J.support = Set.univ) :
    IsIso (naturalComparison J) ↔ IsIso (inclusionMap J) := by
  rw [isIso_criterion J u,← comparison_criterion]
  unfold naturalComparison
  exact ⟨fun h => IsIso.of_isIso_comp_right _ (completionIso J J.support).hom,
    fun h => by infer_instance⟩

end FormalSpace
namespace Intrinsic

theorem sheaf_criterion (R : LocRingSpC) :
    IsFormal R ↔ (∀ n, IsComplexSpace (stage R n)) ∧
      IsIso (FormalSpace.naturalComparison (ideal R)) := by
  rw [FormalSpace.comparison_iso_iff _ (support R)]
  exact ⟨fun a => ⟨a.finite,a.complete⟩,fun a => ⟨a.1,a.2⟩⟩

end Intrinsic
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
