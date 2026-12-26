module

public import ANNSUedaBridge.Ueda81Transport
public import ANNSUedaBridge.Ueda81Lift

/-! # ANNS IV.8.1. Intrinsic invariance and the converse by rechoosing the local lifts. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

variable [T2Space X] (h : interior C = ∅) (ho : A.Order (n+1))

theorem SameJet.cycle_eq (e : A.SameJet B ι (n+1)) :
    (e.presentation h ho).cycle = errorCycle h (e.order ho) := by
  let c : Cycle (degree C n) ((B.ueda h).patches C) := (e.presentation h ho).cycle
  have hv : c.val = (errorCycle h (e.order ho)).val := by
    funext i j p hi hj
    rw [errorCycle_value]
    exact congrArg (· - 1) (e.ratio_eq h ho i j p hi hj)
  change c = _
  generalize c = d at hv ⊢
  cases d
  cases q : errorCycle h (e.order ho)
  rw [q] at hv
  cases hv
  rfl

/-- Independence in the single derived group for J^(n+1) / J^(n+2)
on C, with no identification of different covers assumed. -/
theorem SameJet.obstruction_eq (e : A.SameJet B ι (n+1)) :
    uedaObs h ho = uedaObs h (e.order ho) := by
  rw [uedaObs_eq h (e.order ho),← e.cycle_eq h ho]
  exact (orderFrame h ho).obs_eq _ _ (e.presentation h ho)

theorem obstruction_zero_of_next (hb : A.Order (n+1+1)) :
    uedaObs h ho = 0 := by
  rw [uedaObs_eq]
  apply (errorCycle h ho).zero_iff.mpr
  refine ⟨fun _ => 0,?_⟩
  intro i j p hi hj
  have hf : A.Leading (i := i) (j := j) ⟨p.property,hi,hj⟩ (n+1) 0 := by
    rw [Leading,zero_mul,sub_zero]
    exact hb i j p.val ⟨p.property,hi,hj⟩
  rw [error_value_312 h ho i j p hi hj hf,zero_mul,map_zero,neg_zero]
  exact (sub_zero (0 : R p (n+1))).symm

theorem obstruction_zero_iff_step : uedaObs h ho = 0 ↔ A.OneStep (n+1) := by
  refine ⟨fun e => oneStep_of_lift h ho ((uedaObs_zero h ho).mp e),?_⟩
  rintro ⟨K,Ψ,B,ι,e,hb⟩
  rw [e.obstruction_eq h ho]
  exact obstruction_zero_of_next h _ hb

theorem lift_iff_step : (orderFrame h ho).Lifts ↔ A.OneStep (n+1) :=
  (uedaObs_zero h ho).symm.trans (obstruction_zero_iff_step h ho)

end System

end
end ANNS.ChapterIV.SmoothCurve
