module

public import ANNSUedaBridge.AdicCylinderSeries

/-! # ANNS IV.2.20. The coefficient germs of every order are obtained on a common cylinder -/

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
variable [FiniteDimensional ℂ V] {f : V × ℂ → ℂ}

theorem iterate_regular (n : ℕ) (h : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (ySlope^[n] f) 0 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply'];exact at_zero ih

theorem divided (n : ℕ) (h : AnalyticAt ℂ f 0) :
    divide^[n] (ofFun f h) = ofFun _ (iterate_regular n h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,divide_of]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    simp only [iterate_succ_apply']
    exact EventuallyEq.rfl

def coefficient (f : V × ℂ → ℂ) (n : ℕ) (x : V) := (ySlope^[n] f) (x,0)

theorem regular (n : ℕ) (h : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (coefficient f n) 0 :=
  (iterate_regular n h).comp_of_eq (emb_regular V 0) rfl

theorem formula (n : ℕ) (h : AnalyticAt ℂ f 0) :
    PowerSeries.coeff n ((splitAxis V).expansionMap (ofFun f h)) = ofFun _ (regular n h) := by
  refine ((splitAxis V).coefficients _ n).trans ?_
  change base V (divide^[n] (ofFun f h)) = _
  rw [divided,base,induced]
  rfl

theorem common {r : ℝ} (p : 0 < r) (g : AnalyticOnNhd ℂ f (cylinder V r r)) (n : ℕ) :
    AnalyticOnNhd ℂ (coefficient f n) (ball 0 r) := fun x h =>
  (analyticOnNhd_iterate_ySlope p g n (x,0) ⟨h,mem_ball_self p⟩).comp_of_eq (emb_regular V x) rfl

end Cylinder
end
end ANNS.ChapterIV.JetTopology
