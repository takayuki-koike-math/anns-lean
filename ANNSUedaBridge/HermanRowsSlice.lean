module

public import ANNSUedaBridge.HermanRowsCauchy

/-! # ANNS III.3.11. Horizontal derivatives from the Cauchy estimates. -/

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
def sliceAt (F : ℂ → ℂ) (y x : ℝ) := F (Renormalization.point y x)

theorem disc_row (p : |y| ≤ H-3) (l : |x| < 1/2) :
    ‖Renormalization.point y x‖ ≤ H-1-1 := by
  have e := norm_le_abs_re_add_abs_im (Renormalization.point y x)
  rw [point_re,point_im] at e
  linarith

theorem DiskJet.on_slice (d : DiskJet H M F) (l : ‖Renormalization.point y x‖ ≤ H) :
    HasDerivAt (sliceAt F y) (sliceAt (deriv F) y x) x := by
  have h := (d.reg _ l).differentiableAt.hasDerivAt
  have he : HasDerivAt (fun z : ℂ => F (z + y*I))
      (deriv F (Renormalization.point y x)) x := by
    simpa only [comp_def,mul_one] using h.comp (x:ℂ) ((hasDerivAt_id' _).add_const ((y:ℂ)*I))
  exact he.comp_ofReal

theorem DiskJet.slice (d : DiskJet H M F) (p : |y| ≤ H-3) :
    InnerJet M (sliceAt F y) (sliceAt (deriv F) y) (sliceAt (deriv (deriv F)) y) := by
  have u := d.smaller (show H-1-1 ≤ H by linarith)
  have e := d.derivative.smaller (show H-1-1 ≤ H-1 by linarith)
  have v := d.derivative.derivative
  exact ⟨fun _ l => u.on_slice (disc_row p l),fun _ l => e.on_slice (disc_row p l),
    fun _ l => (v.on_slice (disc_row p l)).continuousAt,fun _ l => u.bound _ (disc_row p l),
    fun _ l => e.bound _ (disc_row p l),fun _ l => v.bound _ (disc_row p l)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
