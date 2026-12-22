module

public import ANNS.ChapterIII.SerreBoundedLifts
public import ANNS.ChapterIII.SerreCyclesSchwartz

/-! # ANNS III.2.132. Strong dual descent for the cycles of smooth forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r} (C : FormTopology.Cover P) (p q : ℕ)
open ANNS.NonnegativeCohomology DolbeaultQuotient

open ANNS.QuotientDual

theorem cycles_boundedLifts (S : Submodule ℂ (cycles (delta (C.differential p)) q)) :
    BoundedLifts S := by
  let : CompleteSpace (cycles (delta (C.differential p)) q) :=
    (closed_cycles _ _).completeSpace_coe
  let : IsUniformAddGroup (cycles (delta (C.differential p)) q) :=
    (cycles (delta (C.differential p)) q).toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology (cycles (delta (C.differential p)) q) :=
    Topology.IsInducing.firstCountableTopology
      (f := (cycles (delta (C.differential p)) q).subtype) .subtypeVal
  let : ContinuousSMul ℝ (cycles (delta (C.differential p)) q) :=
    IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ (cycles (delta (C.differential p)) q) :=
    (PolynormableSpace.withSeminorms ℂ _).toLocallyConvexSpace
  exact (cycles_schwartz C p q).boundedLifts S

theorem cycles_continuous_descend (S : Submodule ℂ (cycles (delta (C.differential p)) q)) :
    Continuous (descend S) :=
  continuous_descend S (cycles_boundedLifts C p q S)

end ANNS.ChapterIII.SupportDuality


