module

public import ANNSUedaBridge.CircleBrjunoEquation

/-! # ANNS III.3.11. The approximate homological inverse on a finite-width strip. -/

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
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}


/-- Solve the linearized rotation equation modulo a constant and a uniformly
small high-frequency remainder. The coefficient n=0 is never divided. -/
theorem Stage.approximate (s : Stage θ k q d) (h : Signal F r M) (hr : d < r)
    (ha : OnAxis F) :
    ∃ U, Signal U (r-d) (M * Real.exp (4*k)) ∧ OnAxis U ∧
      ∀ z ∈ band (r-d), ‖F z - (U (z+θ) - U z) - coeff F 0‖ ≤ M * Real.exp (-61*k) := by
  refine ⟨correction F θ q,⟨sub_pos.mpr hr,fun z _ => correction_hol F θ q z,
    fun z _ => correction_period F θ q z,fun _ hz => s.amplitude h hz⟩,ha.correct θ q,?_⟩
  intro z hz
  rw [s.solve,show F z - (truncate F q z - coeff F 0) - coeff F 0 = F z - truncate F q z by abel]
  exact s.tail h hz

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
