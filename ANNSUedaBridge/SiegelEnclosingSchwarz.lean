module

public import ANNSUedaBridge.AmbientScaleOrder
public import ANNS.ChapterIII.RiemannMapTheorem

/-! # ANNS III.3.24. An invariant disc with unit multiplier is a rotation. -/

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
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
  {b c : ℂ} {θ : ℝ}
open ANNS.ChapterIV.Suspension
open ANNS.ChapterIII
theorem disk_rotation (h : AnalyticOnNhd ℂ g (ball 0 1))
    (m : MapsTo g (ball 0 1) (ball 0 1)) (z : g 0 = 0)
    (e : deriv g 0 = μ) (u : ‖μ‖ = 1) :
    EqOn g (fun x => μ*x) (ball 0 1) := by
  have t : MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    rw [z]; exact m.mono_right ball_subset_closedBall
  have b := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div h.differentiableOn
    t (mem_ball_self zero_lt_one) (by rw [dslope_same,e,u,div_one])
  intro x a
  simpa only [z,zero_add,sub_zero,dslope_same,e,smul_eq_mul,mul_comm x] using b a

/-- The disk model of f obtained from a centered Riemann map g with inverse h. -/
def onDisk (f g h : ℂ → ℂ) : ℂ → ℂ := g ∘ f ∘ h

theorem disk_model (a : Ambient f μ U) (l : V ⊆ U)
    (t : MapsTo f V V) (w : Biholomorphic g h V (ball 0 1)) :
    AnalyticOnNhd ℂ (onDisk f g h) (ball 0 1) ∧ MapsTo (onDisk f g h) (ball 0 1) (ball 0 1) :=
  ⟨fun _ u => (w.forward _ (t (w.invMap u))).comp (f:=f ∘ h)
    ((a.hol _ (l (w.invMap u))).comp (w.backward _ u)),
    fun _ u => w.map (t (w.invMap u))⟩
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
