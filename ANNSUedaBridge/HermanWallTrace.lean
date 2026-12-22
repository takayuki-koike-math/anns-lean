module

public import ANNSUedaBridge.HermanEdgeTolerance
public import ANNSUedaBridge.HermanMirrorLocal

/-! # ANNS III.3.11. Values of the two translated series in a fundamental interval. -/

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
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem EdgeWeight.left (u : EdgeWeight d c g) (p : Profile N f) (j : EdgeJet d 3 M F)
    (l : 1 ≤ A) (i : -1/12 < z.re) (a : z.re-A ≤ -1/2)
    (o : ∀ x, -1/12 < x → f x = 0) :
    vertical (-c) (periodize A (edgeRow c g f F)) z = 0 := by
  have v : (z+↑(-c)*I).re = z.re := by simp
  rw [vertical,(u.patch p j).eq l (by rw [v]; constructor <;> linarith),
    edgeRow,v,o _ i,zero_mul]

theorem EdgeWeight.right (u : EdgeWeight d c g) (p : Profile N f) (j : EdgeJet d 3 M F)
    (l : 1 ≤ A) (i : -1/2 < z.re-A) (a : z.re-A < 1/12) :
    vertical (-c) (periodize A (edgeRow c g f F)) z =
      f (z.re-A) * (g z.im * F (z-A)) := by
  have v : (z+↑(-c)*I).re = z.re := by simp
  have w : (z+↑(-c)*I).im+c = z.im := by simp
  rw [vertical,(u.patch p j).shift l (by rw [v];constructor <;> linarith),
    edgeRow,v,cutSlice,w,sliceAt]
  rw [show point z.im (z.re-A) = z-A by apply Complex.ext <;> simp]
end Herman
end
end ANNS.ChapterIII.Dynamics
