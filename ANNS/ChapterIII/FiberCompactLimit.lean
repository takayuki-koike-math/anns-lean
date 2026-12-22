module

public import ANNS.ChapterIII.FiberCompactCech

/-! # ANNS III.2.207. A nonzero derived scalar class in the limit of coboundaries. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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

attribute [local instance] scalars

def classMap (e : iSup U = W) : cycles L S U →+ cohomology L W 1 :=
  (UnionOne.classMap (X := smooth L S) (unitSheaf L) e).toAddMonoidHom

theorem classMap_apply (e : iSup U = W) (z : cycles L S U) :
    classMap L S e z =
      UnionOne.derived (X := OkaSpace.analytic S) (unitSheaf L) e z.val z.property := rfl

theorem classMap_smul (e : iSup U = W) (c : ℂ) (z : cycles L S U) :
    classMap L S e ((c • z : cycles L S U)) = c • classMap L S e z := by
  let _ := atOpenScalars (X := smooth L S) (unitSheaf L) W 1
  have h := map_smul (UnionOne.classMap (X := smooth L S) (unitSheaf L) e) c z
  change classMap L S e _ = @SMul.smul _ _ _ c (classMap L S e z)
  exact h.trans (congrArg (fun m : Module ℂ (cohomology L W 1) =>
    @SMul.smul ℂ (cohomology L W 1) m.toSMul c (classMap L S e z)) (compatible L S W 1))

theorem classMap_zero (e : iSup U = W) (z : cycles L S U) :
    classMap L S e z = 0 ↔ ∃ v, differential L S U 0 v = z.val :=
  UnionOne.derived_zero (X := OkaSpace.analytic S) (unitSheaf L) e z.val z.property

theorem infinite_of_limit [Countable I] (e : iSup U = W)
    {t : ℕ → cycles L S U} {z : cycles L S U}
    (h : let _ := cycleTopology L S U; Tendsto t atTop (𝓝 z))
    (b : ∀ n, classMap L S e (t n) = 0) (k : classMap L S e z ≠ 0) :
    ¬ FiniteDimensional ℂ (cohomology L W 1) := by
  rw [← compatible L S W 1]
  exact UnionOne.infinite_of_limit (X := smooth L S) (unitSheaf L) e (t := t) (z := z) h b k

end ANNS.ChapterIII.FiberExpansion.Scalar

