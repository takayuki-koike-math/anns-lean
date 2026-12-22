module

public import ANNSUedaBridge.ClosedSteinActions

/-! # ANNS IV.2.17. The lower layer cut out inside a higher one -/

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

open FormalSpace.OpenTower

theorem onLayer_coherent (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    (n : ℕ) : (onLayer J n).IsCoherent :=
  (h.finite n).coherent.sub (onLayer J n).sub.ι
    (Resolution.extend_finite (layer R n).inclusionMap hj)

abbrev inside (R : LocRingSpC) (n m : ℕ) := thick (Intrinsic.ideal (Intrinsic.stage R n)) m

abbrev internalMap (R : LocRingSpC) (n m : ℕ) :=
  (inside R n m).inclusionMap ≫ (layer R n).inclusionMap

def nested (R : LocRingSpC) (d : m ≤ n) :
    (inside R n m).object ≅ (layer R m).object :=
  IteratedQuotient.iso (layer R n) (inside R n m) (layer R m)
    (matching (Intrinsic.support_stage R n) m) (JetStage.vanishes (Intrinsic.ideal R) d)

theorem nested_eq (R : LocRingSpC) (d : m ≤ n) :
    (nested R d).inv ≫ internalMap R n m = (layer R m).inclusionMap := by
  have e : (nested R d).hom ≫ (layer R m).inclusionMap = internalMap R n m :=
    IteratedQuotient.iso_comp (layer R n) (inside R n m) (layer R m)
      (matching (Intrinsic.support_stage R n) m) (JetStage.vanishes (Intrinsic.ideal R) d)
  rw [← e,Iso.inv_hom_id_assoc]

theorem internal_closed (R : LocRingSpC) (n m : ℕ) :
    ClosedEmbedding.Presentation (internalMap R n m) :=
  comp_closed (layer R n).inclusionMap (inside R n m).inclusionMap
    (layer R n).presentation (inside R n m).presentation

def internalIso (R : LocRingSpC) (d : m ≤ n) :
    direct (internalMap R n m) ≅ layers R m :=
  directIso (internal_closed R n m) (layer R m).presentation
    (nested R d).symm (nested_eq R d)

theorem vertical_fact (R : LocRingSpC) (d : m ≤ n) :
    vertical R d = again (layer R n).inclusionMap (inside R n m).inclusionMap ≫
      (internalIso R d).hom := by
  rw [← cancel_epi (project (layer R n)),vertical_eq,← Category.assoc]
  unfold project
  rw [again_comp]
  exact (directIso_eq (internal_closed R n m) (layer R m).presentation
    (nested R d).symm (nested_eq R d)).symm


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
