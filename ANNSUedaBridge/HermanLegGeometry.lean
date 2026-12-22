module

public import ANNSUedaBridge.HermanLegTransfer

/-! # ANNS III.3.11. Geometric sufficient conditions for the inverse step. -/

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
open CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def ChartStep (D : ℝ) : Prop :=
  ∀ {A r s : ℝ}, Room D A r s → ∀ {V : CircleDeg1Liftˣ} {F : ℂ → ℂ},
    BoundedLift V F A s →
    ∃ W G K, BoundedLift W G A⁻¹ r ∧ OrbitChart A F G K ∧
      (1000*s ≤ A → ∃ ξ ∈ band (1/2), G ξ = ξ)

theorem ChartStep.inverse (b : ChartStep D) (h : 3 ≤ D) : InverseStep D := by
  intro A r s u V F a
  obtain ⟨W,G,K,g,c,w⟩ := b u a.raise
  exact ⟨W,G,g,c.transfers a (by linarith [u.input]) g.bandLift (h.trans u.output) w⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
