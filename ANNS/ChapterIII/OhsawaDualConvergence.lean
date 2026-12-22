module

public import ANNS.ChapterIII.OhsawaUnitBounds

/-! # ANNS III.2.196. Weak scalar limits are continuous on each support stage. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2110000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
variable {U V : Type}
variable [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]

variable [ContinuousSMul ℂ U] {L : V → U →L[ℂ] ℂ} {x y : ℕ → V}

theorem UnitBounds.bounded (h : UnitBounds L x y) (z : U) :
    ∃ M : ℝ, ∀ i, ‖L (x i) z‖ ≤ M ∧ ‖L (y i) z‖ ≤ M := by
  have t : Tendsto (fun c : ℂ => c • z) (𝓝 0) (𝓝 0) := by
    have cc : Continuous (fun c : ℂ => c • z) := continuous_id.smul continuous_const
    simpa only [zero_smul] using cc.tendsto 0
  have a : ∀ᶠ c : ℂ in 𝓝[≠] 0, c ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c,p,b⟩ := (a.and
    ((t.eventually h).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨1 / ‖c‖,fun i => ?_⟩
  have d := b i
  simpa only [map_smul,norm_smul,le_div_iff₀' (norm_pos_iff.mpr p)] using d

theorem UnitBounds.converges (h : UnitBounds L x y) (z : U) :
    ∃ w, Tendsto (seriesSum (fun i => L (x i) z) (fun i => L (y i) z)) atTop (𝓝 w) := by
  obtain ⟨M,d⟩ := h.bounded z
  exact series_exists _ _ (M := M) (Eventually.of_forall d)

theorem UnitBounds.limit_continuous [IsTopologicalAddGroup U] (h : UnitBounds L x y)
    (f : U →ₗ[ℂ] ℂ) (t : ∀ z, Tendsto
      (seriesSum (fun i => L (x i) z) (fun i => L (y i) z)) atTop (𝓝 (f z))) : Continuous f := by
  apply continuous_of_local_bound f (M := 4*1)
  filter_upwards [h] with z hz
  obtain ⟨w,d,p⟩ := series_limit (fun i => L (x i) z) (fun i => L (y i) z) (M := 1) hz
  rw [tendsto_nhds_unique (t z) d]
  exact p

end ANNS.ChapterIII.Ohsawa.ClosedRange

