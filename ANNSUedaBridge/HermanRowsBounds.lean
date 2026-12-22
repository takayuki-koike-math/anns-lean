module

public import ANNSUedaBridge.HermanRowsHeight

/-! # ANNS III.3.11. The Fourier weight on a compressed cylinder. -/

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
theorem InnerJet.weight (d : InnerJet M f g h) (y : ℝ) :
    InnerJet (Real.exp 1*M*envelope y)
      (fun x => (attenuate y:ℂ)*f x) (fun x => (attenuate y:ℂ)*g x)
      (fun x => (attenuate y:ℂ)*h x) := by
  have e (z : ℂ) (l : ‖z‖ ≤ M) : ‖(attenuate y:ℂ)*z‖ ≤ Real.exp 1*M*envelope y := by
    rw [norm_mul,mul_right_comm (Real.exp 1) M]
    exact mul_le_mul (attenuate_bound y) l (norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (envelope_pos _).le)
  exact ⟨fun x l => (d.step x l).const_mul _,fun x l => (d.next x l).const_mul _,
    fun x l => continuousAt_const.mul (d.cont x l),
    fun x l => e _ (d.size x l),fun x l => e _ (d.first x l),
    fun x l => e _ (d.second x l)⟩

def rowCut (H : ℝ) (f : ℝ → ℂ) (F : ℂ → ℂ) (y x : ℝ) :=
  f x * ((attenuate y:ℂ) * sliceAt F (cropHeight H y) x)

theorem row_window (s : 10 ≤ H) (p : Profile N f) (d : DiskJet (H-1) M F) (y : ℝ) :
    Window (rowCut H f F y) (4*N*(Real.exp 1*M)*envelope y) := by
  rw [mul_assoc (4*N)]
  exact inner_product p ((d.slice (y:=cropHeight H y) (by linarith [crop_bound s y])).weight y)
end Herman
end
end ANNS.ChapterIII.Dynamics
