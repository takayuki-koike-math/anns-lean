module

public import ANNSUedaBridge.HermanOrbitDistortion

/-! # ANNS III.3.11. The full finite orbit remains inside the given domain of holomorphy. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {α ε H r s t x y d M : ℝ} {n m k : ℕ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ} {z w : ℂ}

theorem Quiet.inside (a : Quiet V F α ε H) (e : ε ≤ 1/4)
    (b : ‖z‖ ≤ H-10) (l : n ≤ digit α) :
    F^[n] (stride V 0*z) ∈ band (α*H+10) := by
  rw [← a.unscale]
  exact a.disk _ (a.disc_point (by linarith) _ (a.stay e b l))

theorem Quiet.iterate (a : Quiet V F α ε H) (e : ε ≤ 1/4)
    (b : ‖z‖ ≤ H-10) (l : n ≤ digit α) :
    AnalyticAt ℂ (F^[n]) (stride V 0*z) := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    have t := Nat.le_of_succ_le l
    rw [iterate_succ']
    exact (a.data.hol _ (a.inside e b t)).comp (ih t)

def transport (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (α : ℝ) (z : ℂ) :=
  (F^[digit α] (stride V 0*z) - 1) / (stride V 0:ℂ)

def overhang (V : CircleDeg1Liftˣ) (α : ℝ) :=
  (1-axisPoint V (digit α))/stride V 0

theorem Quiet.transport_hol (a : Quiet V F α ε H) (e : ε ≤ 1/4)
    (b : ‖z‖ ≤ H-10) : AnalyticAt ℂ (transport V F α) z :=
  (((a.iterate e b le_rfl).comp (f:=fun t : ℂ => stride V 0*t)
    (analyticAt_const.mul analyticAt_id)).sub analyticAt_const).div_const

theorem Quiet.overhang_bounds (a : Quiet V F α ε H) (e : ε ≤ 1/4) :
    overhang V α ∈ Ioo (0:ℝ) 2 :=
  ⟨div_pos (sub_pos.mpr a.before) (a.stride_pos _),
    (div_lt_iff₀ (a.stride_pos _)).mpr (a.last_stride.trans_le (a.endpoint e))⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
