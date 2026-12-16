module

public import Oka.ThirdCoherence
public import Oka.RegularCharts

/-! Oka III in a finite-dimensional complex manifold, with the same input as the ideal sheaf theorem. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.AnalyticSheaf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

open Third Second

abbrev manifoldWeakSheaf (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    (D : Opens X) (Z : Set D) :=
  weakSheaf E D (regularLocus E (ambientSubset D Z))

theorem regularLocus_self (Z : Set E) : regularLocus E Z = smooth Z := rfl

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem analytic_in_chart (D : Opens X) (Z : Set D)
    (hclosed : IsClosed Z) (hZ : LocallyAnalytic (E := E) D Z) (p : D) :
    AnalyticSetAt ((chartAt E p.val).symm ⁻¹' ambientSubset D Z) (chartAt E p.val p.val) := by
  let e := chartAt E p.val
  have h : p.val ∈ e.source := mem_chart_source E _
  by_cases hp : p ∈ Z
  · obtain ⟨V,hV,hpV,hVD,n,f,hf,he⟩ := hZ p hp
    refine ⟨n,fun i => f i ∘ e.symm,fun i =>
      in_coordinates h (holNear_of_open hV (hf i) hpV),?_⟩
    filter_upwards [(chart_inverse_tendsto h).eventually (hV.mem_nhds hpV)] with z hz
    exact (ambient_mem D Z ⟨e.symm z,hVD hz⟩).trans (he ⟨e.symm z,hVD hz⟩ hz)
  · have hU : IsOpen (ambientSubset D Zᶜ) :=
      D.isOpen.isOpenMap_subtypeVal _ hclosed.isOpen_compl
    apply analytic_congr (analytic_empty _)
    filter_upwards [(chart_inverse_tendsto h).eventually (hU.mem_nhds ⟨p,hp,rfl⟩)] with z hz
    obtain ⟨q,hq,he⟩ := hz
    change z ∈ (∅ : Set E) ↔ e.symm z ∈ ambientSubset D Z
    rw [← he,ambient_mem]
    simp [show q ∉ Z from hq]

/-- The weakly holomorphic function sheaf on a closed analytic subset of an
open submanifold, as a coherent module over the ambient structure sheaf. -/
theorem manifold_weakSheaf_coherent (D : Opens X) (Z : Set D)
    (hclosed : IsClosed Z) (hZ : LocallyAnalytic (E := E) D Z) :
    Coherent (structureSheaf (E := E) D) (manifoldWeakSheaf E D Z) := by
  apply weakSheaf_coherent
  intro x hx
  have hp := mem_chart_source E x
  exact chart_criterion hp ((okaIII (analytic_in_chart D Z hclosed hZ ⟨x,hx⟩)).congr
    (regular_chart_germ hp))

end Oka.AnalyticSheaf
