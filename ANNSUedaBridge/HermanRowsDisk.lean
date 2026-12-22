module

public import ANNSUedaBridge.HermanRowsEquation
public import ANNSUedaBridge.CylinderInterpolation
public import ANNSUedaBridge.CollarConjugate

/-! # ANNS III.3.11. Reflection on a closed disk and a bounded extension. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
theorem DiskJet.mirror (d : DiskJet H M F) (s : 0 ≤ H)
    (u : ∀ x : ℝ, conj (F x) = F x) (l : ‖z‖ ≤ H) : F (conj z) = conj (F z) := by
  have a : AnalyticOnNhd ℂ F (closedBall 0 H) :=
    fun w h => d.reg _ (mem_closedBall_zero_iff.mp h)
  have b : AnalyticOnNhd ℂ (imageConj F) (closedBall 0 H) :=
    fun w h => flip_reg (a _ (by simpa using h))
  have t : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] ((0:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (fun _ h => by simp_all)
  have j : ∀ x : ℝ, F x = imageConj F x := fun x => by rw [imageConj,conj_ofReal,u]
  have e := a.eqOn_of_preconnected_of_frequently_eq b (convex_closedBall (0:ℂ) H).isPreconnected
    (by rw [ofReal_zero]; exact mem_closedBall_self s) (t.frequently (Frequently.of_forall j))
    (show conj z ∈ closedBall 0 H by simpa using l)
  simpa only [imageConj,starRingEnd_self_apply] using e

def clipped (H : ℝ) (F : ℂ → ℂ) (z : ℂ) := if ‖z‖ ≤ H then F z else 0

def joinPeriod (H : ℝ) (F : ℂ → ℂ) := blend 1 (clipped H F)

theorem DiskJet.clipped_le (d : DiskJet H M F) (z : ℂ) : ‖clipped H F z‖ ≤ M := by
  rw [clipped]
  split
  · exact d.bound _ ‹_›
  rw [norm_zero]
  exact d.nonneg
end Herman
end
end ANNS.ChapterIII.Dynamics
