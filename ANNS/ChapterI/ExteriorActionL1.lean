module

public import ANNS.ChapterI.ExteriorAction
public import ANNS.ChapterI.AtlasFormPairing

/-! # Local L¹ control of exterior multiplication
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ExteriorAction
open ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {p q k : ℕ}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E)

theorem locallyIntegrable {S : Set E} (hS : IsOpen S)
    (a : E → Form E ℂ (Fin p)) (b : E → Form E F (Fin q))
    (ha : ContinuousOn a S) (hb : LocallyIntegrableOn b S μ) :
    LocallyIntegrableOn (fun y ↦ act (a y) (b y)) S μ := by
  rw [locallyIntegrableOn_iff hS.isLocallyClosed]
  intro K hKU hK
  have h1 : MemLp b 1 (μ.restrict K) :=
    memLp_one_iff_integrable.mpr (hb.integrableOn_compact_subset hKU hK)
  have hg := ha.mono hKU
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hg
  have h2 : MemLp a ⊤ (μ.restrict K) :=
    memLp_top_of_bound (hg.aestronglyMeasurable hK.measurableSet) D
      (ae_restrict_of_forall_mem hK.measurableSet hD)
  exact memLp_one_iff_integrable.mp ((actCLM (p := p) (q := q) (F := F)).memLp_of_bilin 1 h2 h1)

end ANNS.ExteriorAction
