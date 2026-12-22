module

public import ANNS.ChapterIII.FiberTorusAtlas
public import Mathlib.Algebra.Module.ZLattice.Basic
public import ANNS.ChapterIII.RiemannSurfaces

/-! # ANNS III.2.178, (241). Every full lattice in the ordinary complex plane supplies a compact genus-one base. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Elliptic

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open Filter ComplexTangent HolBundle Serre
open ANNS.NonnegativeCohomology
open scoped Bundle
open ANNS
variable (L : Submodule ℤ ℂ) [DiscreteTopology L]

abbrev Curve := ℂ ⧸ L.toAddSubgroup

def toPlane : H 1 ≃L[ℂ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => z 0
      invFun := fun z _ => z
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := by intro z; funext i; rw [Subsingleton.elim i 0]
      right_inv := by intro z; rfl }

def uniformize : AdditiveCovering (H 1) (Curve L) where
  projection := (QuotientAddGroup.mk' L.toAddSubgroup).comp toPlane.toLinearEquiv.toAddEquiv.toAddMonoidHom
  local_homeomorph :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm (isDiscrete_iff_discreteTopology.mpr
      inferInstance)).isLocalHomeomorph.comp toPlane.toHomeomorph.isLocalHomeomorph
  surjective := QuotientAddGroup.mk_surjective.comp toPlane.surjective

abbrev model := atlas (uniformize L)
abbrev curveDim : (model L).Pure 1 := dim _
theorem curveCanonical : CanonicalZero (X := TopCat.of (Curve L)) (curveDim L) :=
  canonical _

omit [DiscreteTopology L] in
theorem connected : ConnectedSpace (Curve L) :=
  (QuotientAddGroup.mk_surjective (s := L.toAddSubgroup)).connectedSpace
    QuotientAddGroup.continuous_mk

variable [IsZLattice ℝ L]

theorem compact : CompactSpace (Curve L) := by
  have a := IsZLattice.isCompact_range_of_periodic L
    (QuotientAddGroup.mk (s := L.toAddSubgroup)) QuotientAddGroup.continuous_mk
    (fun z w hw => QuotientAddGroup.eq.mpr (by simpa using hw))
  rw [QuotientAddGroup.mk_surjective.range_eq] at a
  exact ⟨a⟩

theorem elliptic :
    IsRiemannSurface (model L).object ∧ CompactSpace (model L).object.space ∧
    Module.finrank ℂ (Serre.Group (model L) (scalar (X := TopCat.of (Curve L)) (model L)) 1) = 1 := by
  let := connected L
  let := compact L
  exact ⟨ComplexGeometry.Atlas.riemann (curveDim L),compact L,
    (scalarDimension _ (curveCanonical L)).2⟩

end ANNS.ChapterIII.FiberExpansion.Elliptic

