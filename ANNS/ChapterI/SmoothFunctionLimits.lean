module

public import ANNS.Foundations
public import ANNS.ChapterI.SmoothFunctionTopology

/-! # All-orders locally uniform limits, for ANNS I.6.41

The limit jet is proved to be the Taylor jet of its order-zero component.
This is the analytic closedness ingredient for completeness; no limit
regularity assumption is made.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function Topology
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {l : Filter ι} [l.NeBot]
variable {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ}
variable {G : E → FormalMultilinearSeries ℝ E ℂ}
include hU

/-- Locally uniform convergence of every derivative preserves the entire Taylor jet. -/
theorem hasTaylorSeries_of_locallyUniform_jet
    (hf : ∀ a, ContDiffOn ℝ ∞ (f a) U)
    (hG : ∀ m : ℕ, TendstoLocallyUniformlyOn
      (fun a x ↦ iteratedFDerivWithin ℝ m (f a) U x) (fun x ↦ G x m) l U) :
    HasFTaylorSeriesUpToOn ∞ (fun x ↦ (G x 0).curry0) G U := by
  apply (hasFTaylorSeriesUpToOn_top_iff' le_rfl).mpr
  refine ⟨fun _ _ ↦ rfl, fun m x hx ↦ ?_⟩
  have hc := (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (m + 1) ↦ E) ℂ).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
      (hG (m + 1))
  have hd : ∀ a, ∀ y ∈ U, HasFDerivAt
      (iteratedFDerivWithin ℝ m (f a) U)
      (iteratedFDerivWithin ℝ (m + 1) (f a) U y).curryLeft y := by
    intro a y hy
    exact (((hf a).differentiableOn_iteratedFDerivWithin (m := m)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
      hU.uniqueDiffOn y hy).hasFDerivWithinAt).hasFDerivAt (hU.mem_nhds hy)
  exact (hasFDerivAt_of_tendstoLocallyUniformlyOn hU hc hd
    (fun y hy ↦ (hG m).tendsto_at hy) hx).hasFDerivWithinAt

/-- The order-zero limit is smooth, and all prescribed limits are its actual derivatives. -/
theorem smooth_of_locallyUniform_jet
    (hf : ∀ a, ContDiffOn ℝ ∞ (f a) U)
    (hG : ∀ m : ℕ, TendstoLocallyUniformlyOn
      (fun a x ↦ iteratedFDerivWithin ℝ m (f a) U x) (fun x ↦ G x m) l U) :
    ContDiffOn ℝ ∞ (fun x ↦ (G x 0).curry0) U ∧
      ∀ m x, x ∈ U → G x m =
        iteratedFDerivWithin ℝ m (fun x ↦ (G x 0).curry0) U x := by
  have h := hasTaylorSeries_of_locallyUniform_jet hU hf hG
  exact ⟨h.contDiffOn, fun m x hx ↦
    h.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hU.uniqueDiffOn hx⟩

end ANNS.SmoothFunctions
