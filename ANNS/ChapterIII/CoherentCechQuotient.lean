module

public import ANNS.ChapterIII.CoherentCechDerived

/-! # The quotient map from Čech cocycles to II.3.61 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.Cech

open Oka.Grauert Oka.Transfer
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open Set
open scoped ANNS.ChapterIII.SectionTopology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
variable [Models M]
open ANNS.CompactCohomology ANNS.TopologicalCohomology
open OrderedCech.Comparison Oka.Grauert.Serre
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre
open ANNS.ChapterII.Underlying

variable (M)

/-- No compatibility of the two topologies is an input. -/
theorem quotient [Finite ι] (u : Leray (ab M) U) (q : ℕ) :
    let _ := scalarModule M X.scalars q
    FiniteDimensional ℂ (derivedGroup M q) →
      closedBoundaries M U q ∧ T2Space (Classes M U q) ∧ HasQuotientTopology M u q := by
  let _ := scalarModule M X.scalars q
  let : CompleteSpace (Cycles M U q) := (outgoing M U q).isClosed_ker.completeSpace_coe
  let : IsUniformAddGroup (Cycles M U q) :=
    (outgoing M U q).ker.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology (Cycles M U q) :=
    Topology.IsInducing.firstCountableTopology (f := (outgoing M U q).ker.subtype) .subtypeVal
  dsimp only
  intro fin
  exact quotient_model (boundaries M U q) (derived M u q)

end ANNS.ChapterIII.SectionTopology.Cech
