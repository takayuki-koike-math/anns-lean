module

public import ANNSUedaBridge.HermanSchwarzianChain

/-! # ANNS III.3.11. Periodicity of the real differential invariants. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
variable {f g : ℝ → ℝ} {K : ℝ}
theorem deriv_turn (V : CircleDeg1Liftˣ) : Periodic (deriv (V:CircleDeg1Lift)) 1 := by
  intro x
  rw [← deriv_comp_add_const,show (fun y => (V:CircleDeg1Lift) (y+1)) =
    (fun y => (V:CircleDeg1Lift) y + 1) from funext (V:CircleDeg1Lift).map_add_one,
    deriv_add_const]

theorem period_deriv (h : Periodic f 1) : Periodic (deriv f) 1 := by
  intro x
  rw [← deriv_comp_add_const,show (fun y => f (y+1)) = f from funext h]

theorem nonlinearity_period (V : CircleDeg1Liftˣ) :
    Periodic (nonlinearity (V:CircleDeg1Lift)) 1 := by
  intro x
  rw [nonlinearity,period_deriv (deriv_turn V) x,deriv_turn V x,nonlinearity]

theorem schwarzian_period (V : CircleDeg1Liftˣ) :
    Periodic (schwarzian (V:CircleDeg1Lift)) 1 := by
  intro x
  rw [schwarzian,period_deriv (nonlinearity_period V) x,nonlinearity_period V x,schwarzian]

theorem nonlinearity_id : nonlinearity id = fun _ => 0 := by
  funext x
  simp [nonlinearity]

theorem schwarzian_id (x : ℝ) : schwarzian id x = 0 := by
  simp [schwarzian,nonlinearity_id]
end Herman
end
end ANNS.ChapterIII.Dynamics
