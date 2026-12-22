module

public import ANNSUedaBridge.HermanOrbitHolomorphic

/-! # ANNS III.3.11. In units of the initial step the induced map is uniformly close to a translation. -/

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

def distortion (V : CircleDeg1Liftˣ) (α : ℝ) :=
  stride V (axisPoint V (digit α)) / stride V 0

theorem Quiet.distortion_bound (a : Quiet V F α ε H) (e : ε ≤ 1/4) :
    |distortion V α - 1| ≤ 4*(ε/H^3) := by
  have l := a.stride_pos 0
  rw [distortion,div_sub_one l.ne',abs_div,abs_of_pos l,div_le_iff₀ l]
  exact a.endpoint_diff e

theorem Quiet.transport_eq (a : Quiet V F α ε H) (z : ℂ) :
    transport V F α z = (distortion V α:ℂ) * normalized V F (digit α) z - overhang V α := by
  rw [transport,← a.unscale,distortion,overhang]
  push_cast
  ring

theorem Quiet.transport_error (a : Quiet V F α ε H) (e : ε ≤ 1/4)
    (b : ‖z‖ ≤ H-10) :
    ‖transport V F α z - (z-overhang V α)‖ ≤ 20*(ε/H) := by
  let w := normalized V F (digit α) z
  have t : transport V F α z - (z-overhang V α) =
      ((distortion V α:ℂ)-1)*w + (w-z) := by
    rw [a.transport_eq]
    unfold w
    ring
  have j := a.height
  have h : 4*(ε/H^3)*H ≤ 4*(ε/H) := by
    rw [show 4*(ε/H^3)*H = 4*(ε/H)/H by field_simp]
    exact div_le_self (by linarith [div_pos a.tolerance j]) a.one
  have l : ‖(distortion V α:ℂ)-1‖ ≤ 4*(ε/H^3) := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
    exact a.distortion_bound e
  rw [t]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact (add_le_add ((mul_le_mul l (a.stay e b le_rfl) (norm_nonneg w)
    (by linarith [a.rate])).trans h) (a.normal_bound e b le_rfl)).trans_eq (by ring)

end Herman
end
end ANNS.ChapterIII.Dynamics
