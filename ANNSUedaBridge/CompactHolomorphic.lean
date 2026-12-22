module

public import ANNSUedaBridge.CompactCharts

/-! # ANNS IV.2.27. Closedness of holomorphic functions by III.1 and chart relations. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open ANNS.ChapterIII Oka.AnalyticSheaf
open scoped Manifold ContDiff Classical
namespace Functions
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] {U V : Opens X}
variable {x p : X}

variable [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]

theorem coordinate_test (f : C(U,ℂ)) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (lift f) U ↔
      ∀ p : X,f.comp (back U p) ∈ Holomorphic.compactAlgebra (region U p) := by
  constructor
  · intro h p
    apply Holomorphic.fill_analytic.mpr
    intro z hz
    let e := chartAt (ℂ × ℂ) p
    have ht : pair z ∈ e.target := hz.1
    have ha := in_coordinates (e.map_target ht) (holNear_of_open U.isOpen h hz.2)
    rw [e.right_inv ht] at ha
    apply (ha.comp (pair.analyticAt z)).congr
    filter_upwards [(region U p).isOpen.mem_nhds hz] with y hy
    exact (lift_val f hy.2).trans (Holomorphic.fill_apply (f.comp (back U p)) ⟨y,hy⟩).symm
  intro h p hp
  let e := chartAt (ℂ × ℂ) p
  let g := Holomorphic.fill (region U p) (f.comp (back U p))
  have hd : AnalyticAt ℂ g (pair.symm (e p)) :=
    Holomorphic.fill_analytic.mp (h p) _ (into_region (mem_chart_source _ p) hp)
  have ha := hd.comp (pair.symm.analyticAt (e p))
  have hh := (from_coordinates (mem_chart_source (ℂ × ℂ) p) ha).self_of_nhds
  apply ContMDiffAt.contMDiffWithinAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (mem_chart_source _ p),U.isOpen.mem_nhds hp] with y hy hyU
  exact (fill_back f hy hyU).symm

theorem closed (U : Opens X) :
    IsClosed {f : C(U,ℂ) | ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (lift f) U} := by
  simp_rw [coordinate_test]
  rw [ofPred_forall]
  exact isClosed_iInter (fun p => (Holomorphic.compactAlgebra_closed (region U p)).preimage
    (ContinuousMap.continuous_precomp (back U p)))

end Functions

end
end ANNS.ChapterIV.JetTopology
