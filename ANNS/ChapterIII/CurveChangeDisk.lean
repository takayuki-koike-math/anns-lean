module

public import ANNS.ChapterIII.SourceTransition
public import ANNS.ChapterIII.CurveDegreePull
public import ANNS.ChapterIII.AnalyticZeroSet
public import ANNS.ChapterIII.ComplexLineAtlas

/-! # ANNS III.2.142. Local disk coordinates, including deleted neighborhoods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Atlas
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    (a : A.Pure 1) (x : X) {y : X}

def coordOne : H 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ

def disk (a : A.Pure 1) (x : X) : OpenPartialHomeomorph X ℂ :=
  (a.coord x).trans coordOne.toHomeomorph.toOpenPartialHomeomorph

theorem here : x ∈ (disk a x).source := ⟨a.mem x,trivial⟩

theorem disk_good {g : X → ℂ} (hy : y ∈ (disk a x).source) :
    A.Good g y ↔ AnalyticAt ℂ (g ∘ (disk a x).symm) (disk a x y) := by
  rw [Atlas.good_iff (a.admitted x) hy.1]
  change AnalyticAt ℂ (g ∘ (a.coord x).symm) (a.coord x y) ↔
    AnalyticAt ℂ ((g ∘ (a.coord x).symm) ∘ coordOne.symm) (coordOne (a.coord x y))
  constructor
  · exact fun h => h.comp_of_eq (coordOne.symm.analyticAt _) (coordOne.symm_apply_apply _)
  intro h
  have ht := h.comp (coordOne.analyticAt (a.coord x y))
  simpa only [← Function.comp_assoc, Function.comp_def, coordOne.symm_apply_apply] using ht

theorem disk_punctured {T V : Type} [TopologicalSpace T] [TopologicalSpace V]
    {e : OpenPartialHomeomorph T V} {t : T} (h : t ∈ e.source) :
    Tendsto e (𝓝[≠] t) (𝓝[≠] (e t)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(e.continuousAt h).continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (e.open_source.mem_nhds h)] with z hz he
  exact fun hv => hz (e.injOn he h hv)

theorem disk_symm_punctured :
    Tendsto (disk a x).symm (𝓝[≠] (disk a x x)) (𝓝[≠] x) := by
  have ht := disk_punctured (e:=(disk a x).symm) ((disk a x).map_source (here a x))
  rwa [(disk a x).left_inv (here a x)] at ht

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange