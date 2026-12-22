module

public import ANNSUedaBridge.FactorialContinuity
public import ANNSUedaBridge.FactorialSequence

/-! # ANNS IV.3.4. Injectivity and failure of topological embedding in (288) -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open Laurent Kazama
namespace LinearTube
namespace PowerGerm
variable {A D T : Opens ℂ} {m i j : ℕ} (hm : 0 < m)

theorem spike_germ : ¬ Tendsto (spike hm) atTop (𝓝 0) := by
  intro h
  have t := ((factorial_continuous hm).tendsto 0).comp h
  rw [map_zero] at t
  have u : Tendsto (factorialFunctional hm ∘ spike hm) atTop (𝓝 1) :=
    tendsto_const_nhds.congr (fun n => (spike_value hm n).symm)
  exact zero_ne_one (tendsto_nhds_unique t u)

open Topology in
theorem not_embedding : ¬ IsEmbedding (formal hm) := by
  intro h
  apply spike_germ hm
  apply h.isInducing.tendsto_nhds_iff.mpr
  rw [map_zero]
  exact spike_formal hm

theorem distinction :
    Injective (formal hm) ∧ DenseRange (formal hm) ∧
      factorial ∉ range (formal hm) ∧ ¬ Topology.IsEmbedding (formal hm) :=
  ⟨injective hm,dense hm,factorial_not_mem hm,not_embedding hm⟩

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
