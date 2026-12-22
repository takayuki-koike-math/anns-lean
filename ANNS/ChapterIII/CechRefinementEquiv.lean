module

public import ANNS.ChapterIII.CechQuotientInverse

/-! # ANNS III.2.161, (218). Open mapping on a countable Leray refinement -/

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


theorem frechet_countable [Countable ι] (U : ι → Opens X) (q : ℕ) :
    IsUniformAddGroup (Cochains M U q) ∧ CompleteSpace (Cochains M U q) ∧
      FirstCountableTopology (Cochains M U q) ∧ T2Space (Cochains M U q) ∧
      ContinuousSMul ℂ (Cochains M U q) ∧ PolynormableSpace ℂ (Cochains M U q) :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

variable [Countable ι] [Countable κ] (r : Refines U V)
    (u : Leray (ab M) U) (v : Leray (ab M) V) (q : ℕ)

/-- Refinement without closed image or finite-dimensionality hypotheses. -/
def refineEquiv : Classes M U q ≃L[ℂ] Classes M V q := by
  let _ : CompleteSpace (Cycles M U q) := (outgoing M U q).isClosed_ker.completeSpace_coe
  let _ : CompleteSpace (Cycles M V q) := (outgoing M V q).isClosed_ker.completeSpace_coe
  let _ : IsUniformAddGroup (Cycles M U q) :=
    (outgoing M U q).ker.toAddSubgroup.isUniformAddGroup
  let _ : IsUniformAddGroup (Cycles M V q) :=
    (outgoing M V q).ker.toAddSubgroup.isUniformAddGroup
  let _ : FirstCountableTopology (Cycles M U q) :=
    Topology.IsInducing.firstCountableTopology (f := (outgoing M U q).ker.subtype) .subtypeVal
  let _ : FirstCountableTopology (Cycles M V q) :=
    Topology.IsInducing.firstCountableTopology (f := (outgoing M V q).ker.subtype) .subtypeVal
  let _ : ContinuousSMul ℝ (Cycles M U q) := IsScalarTower.continuousSMul ℂ
  let e := LinearEquiv.ofBijective (onClasses M r q).toLinearMap (bijective M r u v q)
  refine ⟨e,(onClasses M r q).continuous,?_⟩
  exact quotient_inverse (cycleMap _ _ _ _ (square M r q))
    (boundaries M U q).range (boundaries M V q)
    (boundaries_map _ _ (zero_composite M U q) _ _ (zero_composite M V q)
      _ _ _ (lower_square M r q) (square M r q)) e (fun _ => rfl)

theorem refineEquiv_apply (x : Classes M U q) :
    refineEquiv M r u v q x = onClasses M r q x := rfl


end ANNS.ChapterIII.SectionTopology.Cech
