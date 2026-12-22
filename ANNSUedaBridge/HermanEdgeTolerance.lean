module

public import ANNSUedaBridge.HermanEdgeCoefficients

/-! # ANNS III.3.11. A tolerance independent of the height and the horizontal period. -/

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
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem Slopes.edge_tolerance (p : Slopes N) (h : 0 < t) :
    ∃ M : ℝ, 0 < M ∧ M ≤ t ∧ 8*edgeMass N M ≤ t := by
  have l := p.change.pos
  let B := 2048*N*Real.exp 2
  have u : 0 < B := by unfold B;positivity
  refine ⟨min t (t/B),by positivity,min_le_left _ _,?_⟩
  have v := (le_div_iff₀ u).mp (min_le_right t (t/B))
  convert v using 1
  rw [edgeMass]
  unfold B
  ring

theorem universal_correction :
    ∃ N M : ℝ, Slopes N ∧ 0 < M ∧ M ≤ 1/1000000 ∧ 8*edgeMass N M ≤ 1/1000000 ∧
      ∀ A d F, 1 ≤ A → 0 ≤ d → EdgeJet d 4 M F →
      ∃ P, RealCorrection A (edgeMass N M) (wallBar A d F) (wallDz A d F) P := by
  obtain ⟨N,p⟩ := some_slopes
  obtain ⟨M,a,b,c⟩ := p.edge_tolerance (by norm_num : (0:ℝ) < 1/1000000)
  exact ⟨N,M,p,a,b,c,fun _ _ _ l t j => edge_correction l t j p (by linarith)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
