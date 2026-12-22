module

public import ANNSUedaBridge.ExteriorWide

/-! # ANNS III.3.11. Precisely the compactum input needed for local optimality. -/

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
namespace CircleKAM
open Complex ANNS.AnnularCauchy
open scoped ComplexConjugate
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

/-- Input from III.3.18, III.3.20 and (266), for the quadratic polynomial
and arbitrarily small disks only. The external formula is a germ at the
unit circle. No analytic width, small error or obstruction is assumed. -/
def QuadraticCompacta (θ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ)
    (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g),
    IsCompact K ∧ 0 ∈ K ∧ K ⊆ closedBall 0 δ ∧ Quadratic.family θ '' K = K ∧
    Perez.ExteriorHolomorphic K h ∧ ExternalFormula (Quadratic.family θ) h g ∧
    unitRotationNumber p = θ

/-- Only the chosen compacta, not every invariant set, enter (266). -/
theorem QuadraticCompacta.of_branches
    (a : ∀ δ : ℝ, 0 < δ → ∃ (B : OpenPartialHomeomorph ℂ ℂ)
      (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ)
      (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g) (G : ℂ → ℂ) (r : ℝ),
      Perez.SiegelCompactum B K ∧ EqOn B (Quadratic.family θ) B.source ∧
      K ⊆ closedBall 0 δ ∧ Perez.ExteriorHolomorphic K h ∧
      Collar.Extends g G ∧ 1 < r ∧
      (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (B (h z))) ∧
      unitRotationNumber p = θ) :
    QuadraticCompacta θ := by
  intro δ hd
  obtain ⟨B,K,h,g,p,G,r,hk,e,s,w,j,q,v,n⟩ := a δ hd
  exact ⟨K,h,g,p,hk.compact,hk.zero,s,
    (image_congr (e.mono hk.branches.source).symm).trans hk.invariant,w,
    ExternalFormula.of_branch w.toExterior j q v hk.branches.source e,n⟩

/-- A stronger obstruction, formulated directly for maps of the unit circle. -/
def NoTrace (V : CircleDeg1Liftˣ) : Prop :=
  ∀ (μ : Circle) (ℓ : Circle → Circle), Surjective ℓ →
    (∀ z, unitCircleHomeomorph V (ℓ z) = ℓ (μ*z)) → ¬ Welding.HolomorphicTrace ℓ

theorem NoTrace.not_conjugate (a : NoTrace V) (θ : ℝ) : ¬ RotationConjugate V θ := by
  intro c
  obtain ⟨k,H,_,_,_,e,_,w⟩ := c.extensions (g:=unitCircleHomeomorph V) (point_map V)
  exact a _ k k.surjective w ⟨H,e.hol,e.agrees⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
