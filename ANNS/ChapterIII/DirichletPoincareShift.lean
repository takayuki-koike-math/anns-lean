module

public import ANNS.ChapterIII.DirichletPoincareSquare

/-! # ANNS III.2.176. Translation on compact sets and Fubini for continuous functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open MeasureTheory Complex
open scoped ContDiff ENNReal

namespace Planar

variable {u v : ℂ → ℝ} {h : ℝ → ℝ}

namespace Poincare


theorem swap {Y : Type} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] [SFinite μ] {S : Set Y}
    (hK : IsCompact U) (hS : IsCompact S) {f : ℂ → Y → ℝ}
    (hf : ContinuousOn (uncurry f) (U ×ˢ S)) :
    ∫ x in U, (∫ y in S,f x y ∂μ) = ∫ y in S, (∫ x in U,f x y) ∂μ := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.integrableOn_compact (hK.prod hS)

theorem translate (h : MapsTo (fun x => x + a) U V)
    {k : ℂ → ℝ} (hk : Continuous k) (hn : ∀ x,0 ≤ k x) (hv : IsCompact V) :
    ∫ x in U,k (x+a) ≤ ∫ y in V,k y := by
  have he := (measurePreserving_add_right volume a).setIntegral_preimage_emb
    (MeasurableEquiv.addRight a).measurableEmbedding k V
  rw [← he]
  apply setIntegral_mono_set _ (ae_of_all _ fun x => hn _)
    (ae_of_all _ fun _ hx => h hx)
  have hc : IsCompact ((fun x => x+a) ⁻¹' V) :=
    (Homeomorph.addRight a).isCompact_preimage.mpr hv
  exact (hk.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hc

theorem shift_ball {x : ℂ} (hx : x ∈ closedBall z r) :
    MapsTo (fun v => v + x) (closedBall (0:ℂ) (2*r)) (closedBall z (3*r)) := by
  intro v hv
  rw [mem_closedBall,dist_zero_right] at hv
  rw [mem_closedBall] at hx ⊢
  simpa only [dist_eq_norm,add_sub_assoc] using
    ((norm_add_le v (x-z)).trans (show ‖v‖ + ‖x-z‖ ≤ 3*r from by rw [← dist_eq_norm]; linarith))

end Poincare

end Planar

end ANNS.ChapterIII.Uniformization
