module

public import ANNSUedaBridge.HermanQuotientWide

/-! # ANNS III.3.11. Large odd Gauss tails have quotient representatives on arbitrarily prescribed bands. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem Circuit.wide_returns (c : Circuit V H θ) (s : 1 ≤ r) :
    ∀ᶠ k in atTop, ∃ (W : CircleDeg1Liftˣ) (J : ℂ → ℂ), Wide W J (alpha θ (2*k+1)) r ∧
      (RotationConjugate W (alpha θ (2*k+1)) → RotationConjugate V (alpha θ 0)) := by
  filter_upwards [c.prepared s] with k h
  obtain ⟨x,p⟩ := h
  obtain ⟨A,a,J,u⟩ := p.wide s (c.return_commute (2*k) (2*k+1) x)
  have l := signed_positive c.irr k
  rw [c.exchange_number a l] at u
  exact ⟨_,J,u,c.exchange_descend a l⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
