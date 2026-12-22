module

public import ANNS.ChapterIII.FiberCanonicalCharts
public import ANNS.ChapterI.AdditiveCoveringManifold
public import Mathlib.Topology.Covering.Quotient

/-! # ANNS III.2.178, (241). The canonical line for any quotient by a discrete group of translations. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2020000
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
variable {Y : Type} [TopologicalSpace Y] [AddCommGroup Y]
variable (C : AdditiveCovering (H 1) Y)

theorem translate (p q : Y) {x : Y} (hp : x ∈ (C.chart p).source)
    (hq : x ∈ (C.chart q).source) :
    ∃ z : H 1, ⇑((C.chart p).symm.trans (C.chart q)) =ᶠ[𝓝 (C.chart p x)] fun y => y + z := by
  let e := (C.chart p).symm.trans (C.chart q)
  have he : C.chart p x ∈ e.source :=
    ⟨(C.chart p).map_source hp,by
      change (C.chart p).symm (C.chart p x) ∈ (C.chart q).source
      rwa [(C.chart p).left_inv hp]⟩
  have a : ∀ z ∈ e.source, C.projection (e z) = C.projection z := by
    intro z hz
    have ht : (C.chart p).symm z ∈ (C.chart q).source := hz.2
    simpa only [e,OpenPartialHomeomorph.trans_apply,AdditiveCovering.chart,
      C.liftChart_symm] using (C.chart q).left_inv ht
  exact ⟨_,C.lift_eventually_translation e.open_source e.continuousOn a he⟩

def atlas : ComplexGeometry.Atlas Y where
  chart p := ⟨1,C.chart p⟩
  mem := C.mem_chart_source
  transition p q x hp hq := by
    obtain ⟨z,hz⟩ := translate C p q hp hq
    refine ⟨continuousAt_id,?_⟩
    change AnalyticAt ℂ ((C.chart p).symm.trans (C.chart q)) (C.chart p x)
    exact (analyticAt_id.add analyticAt_const).congr hz.symm

theorem dim : (atlas C).Pure 1 := fun _ => rfl

theorem translations : Translations (X := TopCat.of Y) (dim C) :=
  fun p q _ hp hq => translate C p q hp hq

theorem canonical : CanonicalZero (X := TopCat.of Y) (dim C) :=
  canonical_of_translations _ (translations C)

variable (Λ : AddSubgroup (H 1)) [DiscreteTopology Λ]

def quotient : AdditiveCovering (H 1) (H 1 ⧸ Λ) where
  projection := QuotientAddGroup.mk' Λ
  local_homeomorph :=
    (Λ.isAddQuotientCoveringMap_of_comm (isDiscrete_iff_discreteTopology.mpr
      inferInstance)).isLocalHomeomorph
  surjective := QuotientAddGroup.mk_surjective

theorem torus : CanonicalZero (X := TopCat.of (H 1 ⧸ Λ)) (dim (quotient Λ)) :=
  canonical _

end ANNS.ChapterIII.FiberExpansion.Elliptic
