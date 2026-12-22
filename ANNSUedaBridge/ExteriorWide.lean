module

public import ANNSUedaBridge.ExteriorStrip

/-! # ANNS III.3.11. From a small invariant set to a wide analytic lift with the prescribed angle. -/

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

theorem ExternalFormula.wide (a : ExternalFormula f h g)
    (hh : Perez.ExteriorHolomorphic K h) (iv : f '' K = K)
    (inj : InjOn f (ball 0 R)) (reg : AnalyticOnNhd ℂ f (ball 0 R))
    (pr : PreservesUnitOrientation g) (n : unitRotationNumber pr = θ)
    (p : 0 < r) (t : 0 < δ) (s : K ⊆ closedBall 0 δ)
    (b : δ * Real.exp (2*Real.pi*(r+1)) ≤ R) :
    ∃ (V : CircleDeg1Liftˣ) (H : ℂ → ℂ), Wide V H θ r ∧
      ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x) := by
  obtain ⟨V,num,q⟩ := lift_at_angle pr n
  obtain ⟨G,u,hu,w,e⟩ := a
  have o := exterior_branch hh iv inj reg (ring_width_pos (by linarith : 0 < r+1)) t s b
  obtain ⟨J,d,_⟩ := o.extend w hu e
  obtain ⟨H,hH⟩ := d.wide p num q
  exact ⟨V,H,hH,q⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
