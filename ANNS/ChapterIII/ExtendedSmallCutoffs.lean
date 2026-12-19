module

public import ANNS.ChapterIII.ExtendedGlobalSmooth
public import ANNS.ChapterIII.ExtendedDistanceCut

/-! # ANNS III.2.107. Small-gradient cutoffs on complete manifolds with possibly infinite distances -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal

theorem bounded_plateau :
    ∃ b : ℝ → ℝ,ContDiff ℝ ∞ b ∧ (∀ x, b x ∈ Icc 0 1) ∧ b 0 = 0 ∧ (∀ t,|t-1| ≤ 1/4 → b t = 1) ∧
      ∃ D : ℝ,0 < D ∧ ∀ t,‖fderiv ℝ b t‖ ≤ D := by
  let b : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  obtain ⟨c,hc⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (hb.continuous_fderiv (by simp))
  refine ⟨b,hb,(fun _ ↦ ⟨b.nonneg,b.le_one⟩),b.zero_of_le_dist ?_,fun t ht ↦ b.one_of_mem_closedBall ?_,
    max c 1,by positivity,fun t ↦ (hc t).trans (le_max_left _ _)⟩
  · change (1:ℝ)/2 ≤ dist (0:ℝ) 1
    norm_num [Real.dist_eq]
  · rw [mem_closedBall,Real.dist_eq]
    exact ht


universe u
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Type u} [EMetricSpace M] [ChartedSpace G M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "I" => 𝓘(ℝ,G)
variable [IsManifold 𝓘(ℝ,G) ∞ M] [IsContinuousRiemannianBundle G (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "F" => TangentSpace I
variable [IsRiemannianManifold 𝓘(ℝ,G) M]

variable [FiniteDimensional ℝ G]

theorem complete_small_cutoffs [CompleteSpace M] [SigmaCompactSpace M]
    {K : Set M} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ c ∧ HasCompactSupport c ∧ (∀ y, c y ∈ Icc 0 1) ∧
      (∀ y ∈ K, c y = 1) ∧ ∀ y, ‖grad (G := G) c y‖ ≤ ε := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace G M
  obtain ⟨b,hb,h01,hz,hp,D,hD,hb'⟩ := bounded_plateau
  let L := ε/(D*5)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨f,hf,h₁,hl⟩ := distance_cutoff (riemannian_split G) hK hL
  obtain ⟨g,hg,hc,ha,hd⟩ := smooth_compact (G := G) hf hL hl (by norm_num : (0:ℝ) < 1/4)
  refine ⟨b ∘ g,hb.contMDiff.comp hg,hc.comp_left hz,(fun y ↦ h01 (g y)),fun y hy ↦ hp _ ?_,fun y ↦ ?_⟩
  · have h : y ∈ tsupport f := subset_tsupport f (show f y ≠ 0 by rw [h₁ y hy]; norm_num)
    simpa only [h₁ y hy] using ha y h
  · have he : grad (G := G) (b ∘ g) y =
        (fderiv ℝ b (g y)) ∘L grad (G := G) g y := by
      unfold grad
      rw [mfderiv_comp y (hb.contMDiff.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _),
        mfderiv_eq_fderiv]
      rfl
    rw [he]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hb' _) (hd _) (ContinuousLinearMap.opNorm_nonneg _) hD.le).trans ?_)
    unfold L
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : D*5 ≠ 0)]


end ANNS.ChapterIII.ExtendedCutoff
