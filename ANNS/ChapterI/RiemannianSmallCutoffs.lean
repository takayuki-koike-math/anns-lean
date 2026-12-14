module

public import ANNS.ChapterI.RiemannianDistanceCut
public import ANNS.ChapterI.RiemannianGlobalSmooth
public import ANNS.ChapterI.EllipticCutMass

/-! # ANNS I.8.63 — small-gradient cutoffs from completeness, without a geometric input

Hopf–Rinow supplies compact distance neighborhoods. The approximation is then composed with a fixed scalar plateau so the prescribed value is exactly one.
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

namespace ANNS.RiemannianCutoff
open Metric Manifold

universe u
open scoped Bundle
variable {n : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Fin n → ℝ) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
local notation "I" => 𝓘(ℝ,Fin n → ℝ)
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
local notation "E" => (Fin n → ℝ)
local notation "F" => TangentSpace I
variable [IsRiemannianManifold 𝓘(ℝ,Fin n → ℝ) M]

open SmoothBundle.CoordinateCover

theorem complete_small_cutoffs [CompleteSpace M] [SigmaCompactSpace M] :
    SmallCutoffs n M := by
  let : ProperSpace M := proper (n := n)
  intro K hK ε hε
  obtain ⟨b,hb,hz,hp,D,hD,hb'⟩ := plateau
  let L := ε/(D*5)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨f,hf,h₁,hl⟩ := distance_cutoff hK hL
  obtain ⟨g,hg,hc,ha,hd⟩ := smooth_compact (n := n) hf hL hl (by norm_num : (0:ℝ) < 1/4)
  refine ⟨b ∘ g,hb.contMDiff.comp hg,hc.comp_left hz,fun y hy ↦ hp _ ?_,fun y ↦ ?_⟩
  · have h : y ∈ tsupport f := subset_tsupport f (show f y ≠ 0 by rw [h₁ y hy]; norm_num)
    simpa only [h₁ y hy] using ha y h
  · have he : scalarDerivative (n := n) (b ∘ g) y =
        (fderiv ℝ b (g y)) ∘L grad (n := n) g y := by
      unfold scalarDerivative
      rw [mfderiv_comp y (hb.contMDiff.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _),
        mfderiv_eq_fderiv]
      rfl
    rw [he]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hb' _) (hd _) (ContinuousLinearMap.opNorm_nonneg _) hD.le).trans ?_)
    unfold L
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : D*5 ≠ 0)]

end ANNS.RiemannianCutoff
