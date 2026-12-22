module

public import ANNSUedaBridge.ClosedSteinTransport

/-! # ANNS IV.2.17. Ambient finite-order sections and the two orders of restriction -/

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

abbrev layer (R : LocRingSpC) (n : ℕ) := thick (Intrinsic.ideal R) n

abbrev onLayer (J : DefiningIdeal R) (n : ℕ) := imageIdeal (layer R n) J

abbrev layers (R : LocRingSpC) (n : ℕ) := closedModule (layer R n)

abbrev sectionAt (R : LocRingSpC) (n : ℕ) (B : Opens R.space) :=
  Coherence.Sec (layers R n) B

theorem closed_ambient (J D : DefiningIdeal R) :
    ClosedEmbedding.Presentation (ambientMap J D) :=
  comp_closed J.inclusionMap (imageIdeal J D).inclusionMap
    J.presentation (imageIdeal J D).presentation

theorem closed_eqs (J : DefiningIdeal R) (n : ℕ) :
    ClosedEmbedding.Presentation ((equations J n).inclusionMap ≫ J.inclusionMap) :=
  comp_closed J.inclusionMap (equations J n).inclusionMap J.presentation
    (equations J n).presentation

def reorder (J : DefiningIdeal R) (n : ℕ) :
    direct (ambientMap (layer R n) J) ≅ finiteModule J n :=
  directIso (closed_ambient (layer R n) J) (closed_eqs J n)
    (powerIso J (Intrinsic.ideal R) n) (powerIso_eq J (Intrinsic.ideal R) n)

theorem reorder_eq (J : DefiningIdeal R) (n : ℕ) :
    restrictScalars (ambientMap (layer R n) J) ≫ (reorder J n).hom =
      restrictScalars ((equations J n).inclusionMap ≫ J.inclusionMap) :=
  directIso_eq (closed_ambient (layer R n) J) (closed_eqs J n)
    (powerIso J (Intrinsic.ideal R) n) (powerIso_eq J (Intrinsic.ideal R) n)

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
