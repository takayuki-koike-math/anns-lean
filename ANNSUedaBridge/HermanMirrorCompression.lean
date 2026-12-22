module

public import ANNSUedaBridge.HermanMirrorDilation
public import ANNSUedaBridge.CylinderSlice

/-! # ANNS III.3.11. Compression of a unit-period Fourier source without changing its mass. -/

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
open scoped ComplexConjugate NNReal
variable {A M N r u v : ℝ} {z w a b c d : ℂ} {F G H J U V : ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
def compress (r : ℝ) (z : ℂ) := Renormalization.point (z.im/r) z.re

theorem compress_conj (r : ℝ) (z : ℂ) : compress r (conj z) = conj (compress r z) := by
  apply Complex.ext <;> simp [compress,neg_div]

def compressed (r : ℝ) (F : ℂ → ℂ) (z : ℂ) := F (compress r (r*z))

theorem compressed_mode (s : 0 < r) (n : ℤ) (f : ℝ → ℂ) (z : ℂ) :
    mode (freq 1 n) f (compress r (r*z)) = mode (freq r⁻¹ n) f z := by
  simp only [mode,compress,point_re,point_im,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero,
    mul_div_cancel_left₀ _ s.ne',wave,freq,div_one,div_inv_eq_mul,ofReal_mul]
  ring_nf

theorem compressed_source (s : 0 < r) (d : Source 1 M F) :
    Source r⁻¹ M (compressed r F) := by
  obtain ⟨ι,n,m,f,k,t,u,p⟩ := d
  refine ⟨ι,n,m,f,k,t,u,fun z => ?_⟩
  simpa only [compressed_mode s,compressed] using p (compress r (r*z))
end Herman
end
end ANNS.ChapterIII.Dynamics
