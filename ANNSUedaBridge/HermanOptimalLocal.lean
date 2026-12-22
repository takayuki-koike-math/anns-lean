module

public import ANNSUedaBridge.HermanAxisConstruction

/-! # ANNS III.3.11. Optimal local analytic linearization at each prescribed positive width. -/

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
/-- At an irrational angle, local analytic linearization in any prescribed
positive strip is equivalent to convergence of (255). -/
theorem remark_3_11_local_iff (h : Irrational θ) (p : 0 < r) :
    LocalOnStrip θ r ↔ IsBrjuno θ := by
  obtain ⟨D,l,b⟩ := universal_inverse_step
  exact b.local_iff l h p

theorem remark_3_11_wide_iff (h : Irrational θ) :
    WideObstruction θ ↔ ¬ IsBrjuno θ := by
  obtain ⟨D,l,b⟩ := universal_inverse_step
  exact (wide_iff_local_obstruction θ).trans (b.local_obstruction l h)

theorem remark_3_11_no_trace_iff (h : Irrational θ) :
    ArbitrarilyClose θ NoTrace ↔ ¬ IsBrjuno θ := by
  obtain ⟨D,l,b⟩ := universal_inverse_step
  exact local_obstruction_iff_trace.symm.trans (b.local_obstruction l h)

end
end ANNS.ChapterIII.Dynamics
