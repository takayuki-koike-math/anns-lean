module

public import ANNSUedaBridge.AdicCylinderBase

/-! # ANNS IV.2.20. Division by the last coordinate, analytically across the hyperplane -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open scoped Classical
namespace Cylinder
open Oka (HolGerm)
open Oka.HolGerm Oka.Preparation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

open Metric

theorem parameter_ne (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    w V ≠ 0 := by
  intro e
  have z : (fun p : V × ℂ => p.2) =ᶠ[𝓝 0] fun _ => 0 :=
    Germ.coe_eq.mp (congrArg Subtype.val e)
  have t : Tendsto (fun v : ℂ => ((0:V),v)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨v,hv,b⟩ := ((t.eventually z).filter_mono nhdsWithin_le_nhds |>.and
    (eventually_mem_nhdsWithin (s:={(0:ℂ)}ᶜ) (a:=0))).exists
  exact b hv

variable [FiniteDimensional ℂ V] {f : V × ℂ → ℂ}

omit [FiniteDimensional ℂ V] in
theorem cylinder_exists (h : AnalyticAt ℂ f 0) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ f (cylinder V r r) := by
  obtain ⟨r,q,b⟩ := Metric.eventually_nhds_iff_ball.mp h.eventually_analyticAt
  refine ⟨r,q,?_⟩
  intro p hp
  apply b
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact hp

theorem at_zero (h : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (ySlope f) 0 := by
  obtain ⟨r,q,b⟩ := cylinder_exists h
  exact analyticOnNhd_ySlope q f b 0 ⟨mem_ball_self q,mem_ball_self q⟩

def divide (a : Ring V) : Ring V := ofFun _ (at_zero a.representative_analytic)

theorem identity (a : Ring V) : w V * divide a = a - lift V (base V a) := by
  have e : ofFun a.representative a.representative_analytic = a :=
    Subtype.ext a.representative_germ
  unfold divide
  conv_rhs => rw [← e,base,lift,induced,induced]
  exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall (y_mul_ySlope a.representative)))

end Cylinder
end
end ANNS.ChapterIV.JetTopology
