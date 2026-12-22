module

public import ANNSUedaBridge.HermanRowsMass

/-! # ANNS III.3.11. Period charts at one absolute tolerance. -/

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
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
variable {T : CircleDeg1Liftˣ} {ε α : ℝ}

theorem Quiet.coefficient (q : Quiet T U α ε H) (e : ε ≤ 1) :
    DiskJet H (2*(ε/H^2)) (discrepancy T U) := by
  have t := q.tolerance
  exact ⟨by positivity,fun _ h => q.disc_hol e _ (mem_closedBall_zero_iff.mpr h),
    fun _ h => q.discrepancy_bound e h⟩

theorem Quiet.stitch (q : Quiet T U α ε (r+100)) (p : Slopes N)
    (b : choiceBound N ε) (s : 1 ≤ r) :
    Stitch T U (joinPeriod (r+100) (discrepancy T U))
      (barSeries (r+100) (discrepancy T U)) (dzSeries (r+100) (discrepancy T U)) r
      (rowMass N (2*(ε/(r+100)^2))) := by
  have h := q.coefficient (by linarith [b.1])
  obtain ⟨a,d⟩ := p.sources (by linarith) h
  refine ⟨fun z => (h.join_near z).trans (b.size q.one),
    h.join_mirror q.height.le q.disc_real,?_,a,d,fun _ j => p.local_ratio h s j,b.pay q.one⟩
  intro x l
  obtain ⟨k,t⟩ := join_seam q.one (discrepancy T U) l
  rw [k,t,discrepancy,sub_add_cancel]

theorem Slopes.charts (p : Slopes N) (b : choiceBound N ε) : HasCharts ε := by
  intro V G θ y s q
  exact (q.stitch p b s).exists_chart s

theorem some_charts : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/100000 ∧ HasCharts ε := by
  obtain ⟨N,p⟩ := some_slopes
  obtain ⟨ε,s,b⟩ := p.tolerance
  exact ⟨ε,s,b.1,p.charts b⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
