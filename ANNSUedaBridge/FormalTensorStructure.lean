module

public import ANNSUedaBridge.FormalTensorCoherent
public import ANNSUedaBridge.FormalTensorFlat
public import ANNSUedaBridge.FormalTensorNatural
public import ANNS.ChapterIII.ThreeLemma

/-! # ANNS IV.2.19. The unit case isolates the precise structural coherence assertion in IV.2.19 -/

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

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

/-- Completing the structure sheaf as a module agrees with the completed
structure sheaf. This uses only the tensor formula and II.3.99. -/
def structureIso (h : IsComplexSpace R) (hj : J.IsCoherent) :
    sheaf J (scalars R) ≅ scalars (object J) :=
  (tensorIso h hj (M:=scalars R) h.coherent).symm ≪≫ Modules.pullback_structure (ambient J)

/-- In the coherence clause, IV.2.15 for this space is precisely the unit
case. No such hypothesis enters the finite presentation or tensor formula. -/
theorem coherence_iff (h : IsComplexSpace R) (hj : J.IsCoherent) :
    (∀ M : Sh R, Coherent M → Coherent (sheaf J M)) ↔
      CoherentRing (ComplexGeometry.structureSheaf (object J)) := by
  constructor
  · intro k
    exact (k (scalars R) h.coherent).of_iso (structureIso h hj)
  · exact fun hs _ hm => coherent h hj hm hs

theorem coherent_of_formal (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (prior : ∀ T : LocRingSpC, Intrinsic.IsFormal T →
      CoherentRing (ComplexGeometry.structureSheaf T)) : Coherent (sheaf J M) :=
  coherent h hj hm (prior (object J) (formal h hj))


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
