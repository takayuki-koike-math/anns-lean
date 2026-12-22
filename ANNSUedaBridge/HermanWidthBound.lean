module

public import ANNSUedaBridge.HermanStripConjugacy
public import ANNSUedaBridge.ExternalTrace

/-! # ANNS III.3.11. A sufficient width, affine in the Brjuno function, on the actual unit circle. -/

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
open CircleKAM
variable {θ r : ℝ} {V : CircleDeg1Liftˣ} {F : ℂ → ℂ} {g : Circle ≃ₜ Circle}

/-- A coarse absolute bound for III.3.11. The conjugating lift is
univalent on the closed strip of one third of the input half-width. -/
theorem remark_3_11_quantitative (h : Irrational θ) (b : IsBrjuno θ)
    (u : Wide V F θ r) (p : sufficientWidth θ ≤ r)
    (a : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) :
    ∃ (H : ℂ → ℂ) (L : CircleDeg1Liftˣ),
      Chart H (r/3) (r/96) (1/2) ∧ InjOn H (band (r/3)) ∧
      (∀ z ∈ band (r/3), F (H z) = H (z+θ)) ∧
      (∀ x : ℝ, (((L:CircleDeg1Lift) x):ℂ) = H x) ∧
      Welding.HolomorphicTrace (unitCircleHomeomorph L) ∧
      Welding.HolomorphicTrace (unitCircleHomeomorph L).symm ∧
      ∀ z, g (unitCircleHomeomorph L z) = unitCircleHomeomorph L (point θ * z) := by
  obtain ⟨H,L,c,i,t,f,w,k,q⟩ := u.phi_lift h b p
  obtain ⟨U,W,e,d⟩ := analytic_pair w k
  refine ⟨H,L,c,i,t,f,⟨U,e.hol,e.agrees⟩,⟨W,d.hol,d.agrees⟩,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := all_points z
  rw [point_map,a,q,← point_add,point_map]

end
end ANNS.ChapterIII.Dynamics
