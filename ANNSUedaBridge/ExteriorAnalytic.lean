module

public import ANNSUedaBridge.ExteriorObstruction
public import ANNS.ChapterIII.CircleExteriorTrace

/-! # ANNS III.3.11. A counterexample on the unit circle, with a univalent arbitrarily small lift. -/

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

theorem QuadraticCompacta.counterexample (a : QuadraticCompacta θ) (b : ¬ IsBrjuno θ)
    (p : 0 < r) (e : 0 < ε) :
    ∃ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ), Wide V F θ r ∧
      (∀ z ∈ band r, ‖F z - (z+θ)‖ < ε) ∧
      unitRotationNumber (unitCircleHomeomorph_positive V) = θ ∧
      Collar.RealAnalytic (unitCircleHomeomorph V) (unitCircleHomeomorph_positive V) ∧
      NoTrace V ∧ ¬ RotationConjugate V θ := by
  obtain ⟨W,F,d,u,v,c,h⟩ :=
    ArbitrarilyClose.simultaneous ((wide_iff_close θ _).mp (a.wide b)) p e
  obtain ⟨H,J,w,j⟩ := analytic_pair u v
  refine ⟨W,F,d,c,?_,Collar.analytic_of_extensions w j _,h,h.not_conjugate θ⟩
  rw [unitCircleHomeomorph_rotation,← d.number]
  rfl

/-- Local analytic rigidity on one prescribed strip, including the
inverse of the conjugacy. All angles are in turns. -/
def LocalOnStrip (θ r : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ),
    (V:CircleDeg1Lift).translationNumber = θ →
    DifferentiableOn ℂ F (strip r) → (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) →
    (∀ z ∈ strip r, ‖F z - (z+θ)‖ < ε) →
    ∃ k : Circle ≃ₜ Circle, Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
      ∀ z, unitCircleHomeomorph V (k z) = k (point θ * z)

theorem local_on_strip (h : Irrational θ) (b : IsBrjuno θ) (p : 0 < r) :
    LocalOnStrip θ r := by
  obtain ⟨ε,e,m⟩ := remark_3_11_local h b p
  refine ⟨ε,e,?_⟩
  intro W F n u v w
  obtain ⟨k,_,a,t,c,_⟩ := m W F (unitCircleHomeomorph W) n u v w (point_map W)
  exact ⟨k,a,t,c⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
