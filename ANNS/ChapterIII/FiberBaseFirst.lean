module

public import ANNS.ChapterIII.FiberScalarTopology
public import ANNS.ChapterIII.FiberQuotientOne
public import ANNS.ChapterIII.FiberSerreTwist
public import ANNS.ChapterIII.CoherentCechDerived

/-! # ANNS III.2.209. Scalar Čech cocycles on the base and the actual global II.3.61 group. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Scalar

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
open Set Function Filter Topology ComplexGeometry ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology Topology
variable {Y : Type} [TopologicalSpace Y] (L : ComplexGeometry.Atlas Y)
variable (S : IsComplexSpace L.object)
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {I J : Type} {U : I → Opens Y} {V : J → Opens Y}
variable {W Z : Opens Y} {x : Y} {i j k : I}
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] models

open ANNS.NonnegativeCohomology
variable (l : OrderedCech.Leray (ab L S) U)

abbrev GlobalOne := Serre.Group L (unitSheaf L) 1
abbrev Classes (U : I → Opens Y) := UnionOne.quotient (X := smooth L S) (unitSheaf L) U

theorem comp_scalars :
    CartanSerre.scalarModule (unitSheaf L) (smooth L S).scalars 1 =
      CartanSerre.scalarModule (unitSheaf L) L.object.scalar 1 := by
  rw [smooth_scalars]

def globalComparison (l : OrderedCech.Leray (ab L S) U) :
    Classes L S U ≃ₗ[ℂ] GlobalOne L := by
  let _ : Module ℂ (Cech.derivedGroup (X := smooth L S) (unitSheaf L) 1) :=
    CartanSerre.scalarModule (unitSheaf L) (smooth L S).scalars 1
  let f := Cech.derived (X := smooth L S) (unitSheaf L) l 1
  refine
    { toFun := fun z => f z
      invFun := fun z => f.symm z
      left_inv := fun z => f.symm_apply_apply z
      right_inv := fun z => f.apply_symm_apply z
      map_add' := fun z w => f.map_add z w
      map_smul' := ?_ }
  intro c z
  refine (f.map_smul c z).trans ?_
  exact congrArg (fun m : Module ℂ ((Underlying.D (ComplexGeometry.structureSheaf L.object) 1).obj
    (unitSheaf L)) => let _ := m; c • (show (Underlying.D _ 1).obj (unitSheaf L) from f z))
    (comp_scalars L S)

def globalClass : cycles L S U →ₗ[ℂ] GlobalOne L :=
  (globalComparison L S l).toLinearMap.comp
    (UnionOne.projection (X := smooth L S) (unitSheaf L) U)

theorem globalClass_onto : Surjective (globalClass L S l) :=
  (globalComparison L S l).surjective.comp
    (UnionOne.onto_cycles (X := smooth L S) (unitSheaf L) U)

theorem globalClass_zero (z : cycles L S U) :
    globalClass L S l z = 0 ↔ ∃ v, differential L S U 0 v = z.val := by
  let e := globalComparison L S l
  change e (UnionOne.projection (X := smooth L S) (unitSheaf L) U z) = 0 ↔ _
  exact (map_eq_zero_iff e e.injective).trans
    (UnionOne.projection_zero (X := smooth L S) (unitSheaf L) z)

theorem globalClass_eq (z w : cycles L S U) :
    globalClass L S l z = globalClass L S l w ↔
      ∃ v, differential L S U 0 v = z.val - w.val := by
  rw [← sub_eq_zero,← map_sub]
  exact globalClass_zero L S l (z - w)

end ANNS.ChapterIII.FiberExpansion.Scalar



