module

public import ANNSUedaBridge.FormalClosedRecover

/-! # ANNS IV.2.17. Closed formal subspaces and the exact prior results needed for the general statement -/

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

/-- The only part of IV.2.16(i) consumed here is the comparison for
coherent modules. The reverse implication and IV.2.16(ii) are not used. -/
def CoherentComplete (R : LocRingSpC) : Prop :=
  ∀ M : Sh R, Coherent M → IsIso (Adic.compare (Intrinsic.ideal R) M)

theorem of_coherent_complete (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    (hs : CoherentRing (ComplexGeometry.structureSheaf R)) (hc : CoherentComplete R) :
    Intrinsic.IsFormal J.object :=
  formal_of_cyclic h hj ((Adic.complete_iff _ _).mpr (hc _ (closed_coherent hs hj)))

/-- Closed analytic quotients are an immediate instance via III.2.36 and IV.2.9. -/
theorem of_analytic (h : IsComplexSpace R) (hj : LocallyFinitelyGenerated J.asModule) :
    Intrinsic.IsFormal J.object := Intrinsic.example_2_9 (J.closed_space h hj)

theorem support_description (J : DefiningIdeal R) :
    J.support = {x | ∀ (U : Opens R.space) (b : x ∈ U) (s : Ringed.Sections R.space U),
      s ∈ J.onOpen U → R.value ⟨x,b⟩ s = 0} :=
  Set.ext (fun _ => J.mem_support_iff)

end ClosedFormal

/-- ANNS IV.2.17 under the structural coherence conclusion of IV.2.15 and
the forward comparison of IV.2.16(i). The underlying space and the inverse
image of O/J are the construction of (156), with its actual quotient map. -/
theorem proposition_2_17_of_coherent_complete (h : Intrinsic.IsFormal R) (hj : J.IsCoherent)
    (hs : CoherentRing (ComplexGeometry.structureSheaf R))
    (hc : ClosedFormal.CoherentComplete R) : Intrinsic.IsFormal J.object :=
  ClosedFormal.of_coherent_complete h hj.1 hs hc

theorem proposition_2_17_data (h : Intrinsic.IsFormal R) (hj : J.IsCoherent)
    (hs : CoherentRing (ComplexGeometry.structureSheaf R))
    (hc : ClosedFormal.CoherentComplete R) :
    Intrinsic.IsFormal J.object ∧
    J.support = {x | ∀ (U : Opens R.space) (b : x ∈ U) (s : Ringed.Sections R.space U),
      s ∈ J.onOpen U → R.value ⟨x,b⟩ s = 0} ∧
    Nonempty ((TopCat.Sheaf.pullback CommRingCat J.j).obj J.quotient ≅ J.object.space.sheaf) ∧
    (∀ p : J.base, Nonempty (J.Q p ≃+* J.object.space.presheaf.stalk p) ∧
      Nonempty (J.object.space.residueField p ≃+* ℂ)) :=
  ⟨proposition_2_17_of_coherent_complete h hj hs hc,ClosedFormal.support_description J,
    J.formula_156.2.1,J.formula_156.2.2.2.2.2⟩

end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
