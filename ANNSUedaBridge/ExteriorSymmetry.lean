module

public import ANNSUedaBridge.ExteriorInjective

/-! # ANNS III.3.11. An analytic circle germ with an injective exterior branch. -/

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

structure RingExtension (g : Circle ≃ₜ Circle) (G : ℂ → ℂ) (r : ℝ) : Prop where
  width : 1 < r
  trace : Collar.Extends g G
  hol : AnalyticOnNhd ℂ G (annulus r⁻¹ r)
  inj : InjOn G (annulus r⁻¹ r)
  nonzero : ∀ z ∈ annulus r⁻¹ r, G z ≠ 0

theorem OuterBranch.extend (a : OuterBranch G r) (b : Collar.Extends g H) (p : 1 < t)
    (v : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < t → H z = G z) :
    ∃ J, RingExtension g J r ∧ EqOn J G (annulus 1 r) := by
  have d := a.join H
  have e := join_outer_extends b p v
  refine ⟨extendOuter (joinOuter G H),⟨a.width,extend_outer_extends e,
    d.reflected_hol e,d.reflected_inj e,fun _ hz => d.no_zero e hz⟩,?_⟩
  intro z hz
  rw [extend_outer_eq _ hz.1.le,joinOuter,ite_eq_left hz.1]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
