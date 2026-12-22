module

public import ANNSUedaBridge.WideWitness
public import ANNS.ChapterIII.CircleExteriorTrace
public import ANNS.ChapterIII.CircleRadial

/-! # ANNS III.3.11. Extending the analytic lift and its inverse to an annulus. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Complex
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

theorem point_map (L : CircleDeg1Liftˣ) (x : ℝ) :
    unitCircleHomeomorph L (point x) = point ((L:CircleDeg1Lift) x) :=
  unitCircleMap_projection _ _

theorem point_add (x y : ℝ) : point (x+y) = point y * point x := by
  rw [point,add_comm,mul_add,Circle.exp_add]
  rfl

theorem analytic_pair (a : AnalyticOnNhd ℝ (L:CircleDeg1Lift) univ)
    (b : AnalyticOnNhd ℝ (↑L⁻¹:CircleDeg1Lift) univ) :
    ∃ H J, Collar.Extends (unitCircleHomeomorph L) H ∧
      Collar.Extends (unitCircleHomeomorph L).symm J := by
  obtain ⟨H,p⟩ := Collar.extend (g:=unitCircleHomeomorph L)
    (f:=(L:CircleDeg1Lift)) (fun x => a x (mem_univ x)) (fun x => (point_map L x).symm)
  obtain ⟨J,q⟩ := Collar.extend (g:=(unitCircleHomeomorph L).symm)
    (f:=(↑L⁻¹:CircleDeg1Lift)) (fun x => b x (mem_univ x)) (by
      intro x
      apply (unitCircleHomeomorph L).injective
      rw [Homeomorph.apply_symm_apply]
      change unitCircleHomeomorph L (point _) = point x
      rw [point_map,CircleDeg1Lift.units_apply_inv_apply])
  exact ⟨H,J,p,q⟩

theorem RotationConjugate.extensions (a : RotationConjugate V θ)
    (p : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) :
    ∃ k : Circle ≃ₜ Circle, ∃ H J, PreservesUnitOrientation k ∧ PreservesUnitOrientation k.symm ∧
      Collar.Extends k H ∧ Collar.Extends k.symm J ∧ ∀ z, g (k z) = k (point θ * z) := by
  obtain ⟨L,u,w,c⟩ := a
  obtain ⟨H,J,e,h⟩ := analytic_pair u w
  refine ⟨unitCircleHomeomorph L,H,J,unitCircleHomeomorph_positive L,?_,e,h,?_⟩
  · exact unitCircleHomeomorph_positive L⁻¹
  intro z
  obtain ⟨x,rfl⟩ := all_points z
  rw [point_map,p,c,← point_add,point_map]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
