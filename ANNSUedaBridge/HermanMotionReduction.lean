module

public import ANNSUedaBridge.HermanMotionOverlap

/-! # ANNS III.3.11. Sufficient data for the analytic construction on the cylinder. -/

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
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def QuotientConstruction : Prop :=
  ∀ {A d r : ℝ} {F J : ℂ → ℂ} {V : CircleDeg1Liftˣ},
    PeriodData A d r F J → SmoothPair V → (V:CircleDeg1Lift).translationNumber = A →
    (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) →
    ∃ W G K, BoundedLift W G A⁻¹ r ∧ OrbitChart A F G K ∧
      (1000*d ≤ A → ∃ ξ ∈ band (1/2), G ξ = ξ)

theorem QuotientConstruction.chartStep (b : QuotientConstruction) :
    ∃ D : ℝ, 3 ≤ D ∧ ChartStep D := by
  obtain ⟨M,_,w⟩ := universal_period_data
  refine ⟨stepFloor M,by linarith [stepFloor_large M],?_⟩
  intro A r s h V F a
  obtain ⟨J,p⟩ := w h a
  obtain ⟨W,G,K,g,c,t⟩ := b p a.real_analytic a.number a.real
  exact ⟨W,G,K,g,c,fun j => t (by linarith [edgeLoss_lower M])⟩

theorem QuotientConstruction.inverse (b : QuotientConstruction) :
    ∃ D : ℝ, 1 ≤ D ∧ InverseStep D := by
  obtain ⟨D,l,u⟩ := b.chartStep
  exact ⟨D,by linarith,u.inverse l⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
