module

public import ANNS.ChapterIII.CechNaturalIndependence
public import ANNS.ChapterIII.CoherentCechQuotient

/-! # ANNS III.2.161, (218). Countable Leray covers in the finite-dimensional case -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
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
theorem quotient_countable [Countable ι] (u : Leray (ab M) U) (q : ℕ) :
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


/-- When finite-dimensionality holds, (218) recovers the module topology. -/
theorem intrinsic_finite (q : ℕ) :
    let _ := scalarModule M X.scalars q
    FiniteDimensional ℂ (derivedGroup M q) → intrinsic M q = derivedTopology M q := by
  let _ := scalarModule M X.scalars q
  dsimp only
  intro h
  let u := leray_family M (FiberExpansion.UnionOne.chosen (X:=X) ⊤)
  have h₁ : intrinsic M q = TopologicalSpace.coinduced (toDerived M u q) inferInstance := by
    let _ := intrinsic M q
    exact (quotient_218 M u q).eq_coinduced
  refine h₁.trans (Eq.symm ?_)
  let _ := derivedTopology M q
  exact (quotient_countable M u q h).2.2.eq_coinduced

end ANNS.ChapterIII.SectionTopology.Cech
