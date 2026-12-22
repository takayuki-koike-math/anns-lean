module

public import ANNS.ChapterIII.ExtendedUniformChart

/-! # ANNS III.2.107, generalizing I.8.63 (RiemannianLocalSmooth). A local Lipschitz approximation with a uniform bound for the manifold derivative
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

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Type*} [EMetricSpace M] [ChartedSpace G M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "I" => 𝓘(ℝ,G)
variable [IsManifold 𝓘(ℝ,G) ∞ M]
local notation "F" => TangentSpace I

variable {x : M} {U K : Set M} {L d : ℝ} {f : M → ℝ}

theorem local_smoothing (hc : Controlled (G := G) x U)
    (hK : IsCompact K) (hku : K ⊆ U) (hL : 0 < L)
    (hf : ∀ y z (r : ℝ),0 ≤ r → edist y z ≤ ENNReal.ofReal r → f y ≤ f z + L * r) (hd : 0 < d) :
    ∃ u : M → ℝ,∀ y ∈ K,ContMDiffAt I 𝓘(ℝ) ∞ u y ∧ |u y - f y| ≤ d ∧
      ‖grad (G := G) u y‖ ≤ 4 * L := by
  let T := frame (G := G) x
  let N := normal (G := G) x
  let a := fun v : F x ↦ f ((extChartAt I x).symm (T v))
  have ha (y) (hy : y ∈ K) : a (N y) = f y := by
    change f ((extChartAt I x).symm (T (T.symm (extChartAt I x y)))) = f y
    rw [T.apply_symm_apply,(extChartAt I x).left_inv (by simpa using hc.source (hku hy))]
  have hN : ContinuousOn N K := fun y hy ↦ (normal_smooth (hc.source (hku hy))).continuousAt.continuousWithinAt
  have hb : ∀ y ∈ N '' K,∀ z ∈ N '' K,a y ≤ a z + (2*L) * dist y z := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [ha y hy,ha z hz]
    have h := hf y z _ (by positivity) (hc.inverse y (hku hy) z (hku hz))
    linarith
  obtain ⟨g,hg,hg'⟩ := SmoothLipschitz.approximate (hK.image_of_continuousOn hN)
    (by positivity) hb hd
  have hl : LipschitzWith ⟨2*L,by positivity⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq]
    change |g y - g z| ≤ (2*L) * dist y z
    have h := hg.2 z y
    rw [dist_comm] at h
    exact abs_le.mpr ⟨by linarith,by linarith [hg.2 y z]⟩
  refine ⟨g ∘ N,fun y hy ↦ ⟨hg.1.contMDiff.contMDiffAt.comp y
    (normal_smooth (hc.source (hku hy))),?_,?_⟩⟩
  · obtain ⟨h₁,h₂⟩ := hg' _ (mem_image_of_mem N hy)
    rw [ha y hy] at h₁ h₂
    exact (abs_of_nonneg (sub_nonneg.mpr h₁)).le.trans (sub_le_iff_le_add'.mpr h₂)
  · rw [grad_normal (hc.source (hku hy)) hg.1]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    have hg₁ : ‖fderiv ℝ g (N y)‖ ≤ 2*L := norm_fderiv_le_of_lipschitz ℝ hl
    exact (mul_le_mul hg₁ (hc.bound y (hku hy)).le (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans
      (by linarith)

end ANNS.ChapterIII.ExtendedCutoff
