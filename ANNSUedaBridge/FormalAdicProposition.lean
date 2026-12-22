module

public import ANNSUedaBridge.FormalAdicStages
public import ANNSUedaBridge.FormalAdicComplete

/-! # ANNS IV.2.18. Completion along a coherent ideal is a formal complex space -/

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

open Tower
namespace FormalSpace
open JetStage

/-- ANNS IV.2.18, pp.614–615. The finite-stage condition and the
canonical map to the completion here use the intrinsic vanishing ideal,
also when J is nonradical. -/
theorem formal (h : IsComplexSpace R) (hj : J.IsCoherent) :
    Intrinsic.IsFormal (object J) :=
  ⟨inner_complex h hj, complete_intrinsic h hj⟩

/-- The completion as an object of the full subcategory of IV.2.11. -/
def asFormal (h : IsComplexSpace R) (hj : J.IsCoherent) : Intrinsic.FCS :=
  ⟨object J,formal h hj⟩

/-- Proposition IV.2.18. The specified map is over the inclusion of the
support, with the canonical map on each stalk. -/
theorem proposition_2_18 (h : IsComplexSpace R) (hj : J.IsCoherent) :
    Intrinsic.IsFormal (object J) ∧
    (∀ p : J.base, (inclusionMap J).val.base p = p.val) ∧
    (∀ p : J.base, ((inclusionMap J).val.stalkMap p).hom = Model.entry J p) ∧
    ∀ p : J.base, Injective ((inclusionMap J).val.stalkMap p) :=
  ⟨formal h hj, inclusion_base J, ambient_stalk J, inclusion_injective J h⟩

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
