module

public import ANNSUedaBridge.HardyDerivative

/-! # ANNS III.3.13. Multilinear powers in a Hardy–Sobolev algebra. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

def powers (hs : 0 < s) : FormalMultilinearSeries ℂ H H
  | 0 => ContinuousMultilinearMap.constOfIsEmpty ℂ _ unit
  | n+1 => ContinuousMultilinearMap.uncurryRight
      (Ei:=fun _ : Fin (n+1) => H) ((mul hs).compContinuousMultilinearMap (powers hs n))

theorem powers_diag (hs : 0 < s) (n : ℕ) (a : H) :
    powers hs (n+1) (fun _ => a) = mul hs (powers hs n (fun _ => a)) a := by
  rw [powers]
  rfl

theorem ev_power (hs : 0 < s) (n : ℕ) (a : H) (hz : ‖z‖ < 1) :
    ev s hz (powers hs n (fun _ => a)) = ev s hz a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ev_unit s hz
  | succ n ih => rw [powers_diag,ev_mul,ih,pow_succ]

theorem powers_bound (hs : 0 < s) (n : ℕ) :
    ‖powers hs n‖ ≤ ‖powers hs 0‖ * ‖mul hs‖^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change ‖ContinuousMultilinearMap.uncurryRight (Ei:=fun _ : Fin (n+1) => H)
      ((mul hs).compContinuousMultilinearMap (powers hs n))‖ ≤ _
    rw [ContinuousMultilinearMap.uncurryRight_norm]
    refine ((mul hs).norm_compContinuousMultilinearMap_le _).trans ?_
    rw [pow_succ,← mul_assoc,mul_comm ‖mul hs‖]
    exact mul_le_mul_of_nonneg_right ih (norm_nonneg (mul hs))

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
