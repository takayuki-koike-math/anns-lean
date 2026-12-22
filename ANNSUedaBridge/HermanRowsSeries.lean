module

public import ANNSUedaBridge.HermanRowsPatch

/-! # ANNS III.3.11. Identifying the Fourier reconstruction on the frame. -/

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
def rowSeries (H : ℝ) (f : ℝ → ℂ) (F : ℂ → ℂ) := periodize 1 (rowCut H f F)

theorem row_left (s : 10 ≤ H) (p : Profile N f) (d : DiskJet (H-1) M F)
    (l : -1/12 < z.re) (v : z.re-1 ≤ -1/2) (o : ∀ x, -1/12 < x → f x = 0) :
    rowSeries H f F (compress H z) = 0 := by
  rw [rowSeries,(row_patch s p d).eq le_rfl (by
    rw [compress,point_re]
    constructor <;> linarith),rowCut,compress,point_re,o _ l,zero_mul]

theorem row_right (s : 10 ≤ H) (p : Profile N f) (d : DiskJet (H-1) M F)
    (l : -1/2 < z.re-1) (v : z.re-1 < 1/12) (w : |z.im| ≤ H-10) :
    rowSeries H f F (compress H z) = f (z.re-1)*F (z-1) := by
  obtain ⟨a,b⟩ := crop_exact (by linarith : 0 < H) w
  rw [rowSeries,(row_patch s p d).shift le_rfl (by
    rw [compress,point_re]
    constructor <;> linarith),rowCut,compress,point_re,point_im,a,b,ofReal_one,one_mul,sliceAt]
  congr 2
  apply Complex.ext <;> simp
end Herman
end
end ANNS.ChapterIII.Dynamics
