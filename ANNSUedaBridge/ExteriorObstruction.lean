module

public import ANNSUedaBridge.ExteriorCompacta

/-! # ANNS III.3.11. Arbitrarily wide counterexamples from the quadratic compacta. -/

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

open SmallCycles

theorem QuadraticCompacta.wide (a : QuadraticCompacta θ) (b : ¬ IsBrjuno θ) :
    ArbitrarilyWide θ NoTrace := by
  intro r hr
  obtain ⟨δ,p,t,u⟩ := exterior_scale (ring_width_pos (by linarith : 0 < r+1))
    (by norm_num : 0 < (1:ℝ)/2)
  obtain ⟨K,h,g,pr,c,z,s,iv,w,f,n⟩ := a δ p
  obtain ⟨V,F,d,e⟩ := f.wide w iv (Welding.polynomial_inj θ)
    (Welding.polynomial_hol _ _) pr n hr p s u
  have eq : unitCircleHomeomorph V = g := by
    ext x
    obtain ⟨x,rfl⟩ := all_points x
    rw [e,point_map]
  refine ⟨V,F,d,?_⟩
  intro μ ℓ o l
  rw [eq] at l
  exact external_no_trace b w.toExterior c z iv (s.trans (closedBall_subset_ball t)) f o l

theorem QuadraticCompacta.local_obstruction (a : QuadraticCompacta θ) (b : ¬ IsBrjuno θ) :
    LocalObstruction θ := by
  apply (wide_iff_local_obstruction θ).mp
  intro r hr
  obtain ⟨V,F,c,d⟩ := a.wide b r hr
  exact ⟨V,F,c,d.not_conjugate θ⟩

theorem QuadraticCompacta.local_iff (a : QuadraticCompacta θ) (h : Irrational θ) :
    LocalObstruction θ ↔ ¬ IsBrjuno θ :=
  ⟨fun c => c.not_brjuno h,a.local_obstruction⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
