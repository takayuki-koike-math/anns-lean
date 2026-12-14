module

public import ANNS.ChapterI.ManifoldRegularPoint

/-! # Constructing a smooth manifold from local identifications with another manifold -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothModels

structure Presentation (ι E X M : Type*) [TopologicalSpace X] [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] where
  piece : ι → OpenPartialHomeomorph X M
  covers : ∀ x, ∃ i, x ∈ (piece i).source
  changes : ∀ i j, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ((piece i).symm.trans (piece j))
    ((piece i).symm.trans (piece j)).source

namespace Presentation
variable {ι E X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : Presentation ι E X M)

def chart (i : ι) (p : M) := (A.piece i).trans (chartAt E p)

@[instance_reducible] def chartedSpace : ChartedSpace E X where
  atlas := {e | ∃ i p, A.chart i p=e}
  chartAt x := A.chart (A.covers x).choose (A.piece (A.covers x).choose x)
  mem_chart_source x := ⟨(A.covers x).choose_spec,mem_chart_source E _⟩
  chart_mem_atlas _ := ⟨_,_,rfl⟩

theorem chart_smooth (i j : ι) (p q : M) :
    let e := (A.chart i p).symm.trans (A.chart j q)
    ContDiffOn ℝ ∞ e e.source := by
  let e := (A.chart i p).symm.trans (A.chart j q)
  have h₁ : MapsTo (chartAt E p).symm e.source ((A.piece i).symm.trans (A.piece j)).source :=
    fun _ hz ↦ ⟨hz.1.2,hz.2.1⟩
  have h₂ : MapsTo (((A.piece i).symm.trans (A.piece j)) ∘ (chartAt E p).symm)
      e.source (chartAt E q).source := fun _ hz ↦ hz.2.2
  have h₃ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm e.source :=
    contMDiffOn_chart_symm.mono fun _ hz ↦ hz.1.1
  exact (contMDiffOn_chart.comp ((A.changes i j).comp h₃ h₁) h₂).contDiffOn

theorem isManifold : letI := A.chartedSpace; IsManifold 𝓘(ℝ,E) ∞ X := by
  let := A.chartedSpace
  apply isManifold_of_contDiffOn
  rintro e e' ⟨i,p,rfl⟩ ⟨j,q,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,preimage_id,range_id,inter_univ] using A.chart_smooth i j p q

theorem maximal (i : ι) (p : M) : letI := A.chartedSpace
    A.chart i p ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X := by
  let := A.chartedSpace
  let := A.isManifold
  exact IsManifold.subset_maximalAtlas ⟨i,p,rfl⟩

end Presentation

end ANNS.SmoothModels
