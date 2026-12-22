module

public import ANNSUedaBridge.HermanOptimalExamples

/-! # ANNS III.3.11. Optimal global analytic linearization at an irrational angle. -/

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
variable {θ r ε : ℝ}
/-- The global assertion quantifies over every orientation-preserving
real analytic diffeomorphism with the indicated rotation class. -/
theorem remark_3_11_global_iff (h : Irrational θ) :
    GloballyLinearizable θ ↔ IsHerman θ := by
  obtain ⟨D,l,b⟩ := universal_inverse_step
  exact b.global_iff l h

theorem remark_3_11_global_trace_iff (h : Irrational θ) :
    (∀ (g : Circle ≃ₜ Circle) (o : PreservesUnitOrientation g),
      Collar.RealAnalytic g o → unitRotationNumber o = θ → HasTrace g) ↔ IsHerman θ :=
  global_trace_iff.symm.trans (remark_3_11_global_iff h)

/-- Failure of the Herman condition obstructs universal linearization,
even if one allows analytic surjections from rotations. -/
theorem remark_3_11_global_failure (h : Irrational θ) (o : ¬ IsHerman θ) :
    ∃ (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g),
      Collar.RealAnalytic g p ∧ unitRotationNumber p = θ ∧
      ¬ HasTrace g ∧ ¬ AnalyticRotation g θ := by
  obtain ⟨D,l,b⟩ := universal_inverse_step
  obtain ⟨V,_,e,j,q⟩ := (b.real_obstruction l h o).witness
  have t := noTrace_iff_hasTrace.mp q
  exact ⟨_,_,j,e,t,fun u => t ((analytic_trace_iff j e).mpr u)⟩

end
end ANNS.ChapterIII.Dynamics
