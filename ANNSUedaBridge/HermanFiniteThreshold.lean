module

public import ANNSUedaBridge.HermanFiniteChain

/-! # ANNS III.3.11. A universal starting half-width and only finitely many single-map estimates. -/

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
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
variable {d : ℝ → ℝ → ℝ}

/-- The threshold is uniform in the angle, the map and the first
index. The number of steps depends only on the angle and that index. -/
theorem finite_threshold (B : ℝ) (p : 1 ≤ C) :
    ∃ R : ℝ, 0 < R ∧ B ≤ R ∧ ∀ θ, IsHerman θ → ∀ m : ℕ, ∃ k : ℕ,
      ∀ (d : ℝ → ℝ → ℝ), (∀ i < k, SingleStep d B C (alpha θ (m+i))) →
      ∀ (V : CircleDeg1Liftˣ) (r : ℝ), R ≤ r → Ready d (alpha θ m) r V →
      RotationConjugate V (alpha θ m) := by
  obtain ⟨A,D,v,b,a⟩ := budget p B
  refine ⟨4*D,by linarith [a.positive.2.2],by linarith [a.positive.2.2],?_⟩
  intro θ h m
  obtain ⟨k,u⟩ := h.2.2 m
  exact ⟨k,fun _ s _ _ j o => a.finish h.1 h.2.1 v b o j u s⟩

theorem uniform_width (p : 1 ≤ C) (b : ∀ θ : ℝ, Irrational θ → 0 < θ → θ < 1 →
    SingleStep d B C θ) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ (m : ℕ) (V : CircleDeg1Liftˣ) (r : ℝ),
      R ≤ r → Ready d (alpha θ m) r V → RotationConjugate V (alpha θ m) := by
  obtain ⟨R,v,_,a⟩ := finite_threshold B p
  refine ⟨R,v,fun θ h m => ?_⟩
  obtain ⟨_,s⟩ := a θ h m
  exact s d fun _ _ => b _ (irrational h.1 _) (alpha_pos h.1 _) (alpha_lt _ _)

end Herman
end
end ANNS.ChapterIII.Dynamics
