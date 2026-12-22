module

public import ANNSUedaBridge.HermanQuotientClass

/-! # ANNS III.3.11. Herman's global sufficiency on the unit circle. -/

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
open Herman CircleKAM
variable {θ : ℝ} {g : Circle ≃ₜ Circle} {u : PreservesUnitOrientation g}

/-- The global sufficiency assertion of Remark III.3.11. The map and its
inverse are real analytic. There is no hypothesis on the width of an
extension or the size of the perturbation. -/
theorem remark_3_11_global (h : IsHerman θ) (a : Collar.RealAnalytic g u)
    (q : unitRotationNumber u = θ) :
    ∃ k : Circle ≃ₜ Circle, ∃ p : PreservesUnitOrientation k,
      Collar.RealAnalytic k p ∧ Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
      ∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z) := by
  obtain ⟨V,b,t⟩ := rotation_at_angle h a q
  obtain ⟨k,H,J,p,_,c,d,l⟩ := t.extensions b
  exact ⟨k,p,Collar.analytic_of_extensions c d p,⟨H,c.hol,c.agrees⟩,⟨J,d.hol,d.agrees⟩,l⟩

theorem remark_3_11_analytic (h : IsHerman θ) (a : Collar.RealAnalytic g u)
    (q : unitRotationNumber u = θ) : AnalyticRotation g θ := by
  obtain ⟨_,p,t⟩ := rotation_at_angle h a q
  exact circle_rotation t p
end
end ANNS.ChapterIII.Dynamics
