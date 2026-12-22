module

public import ANNSUedaBridge.HermanEdgeWeighted

/-! # ANNS III.3.11. Continuous Fourier data supported in a horizontal window. -/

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
def edgeRow (c : ℝ) (g f : ℝ → ℂ) (F : ℂ → ℂ) (y x : ℝ) :=
  f x * cutSlice c g F y x

theorem EdgeWeight.continuous (u : EdgeWeight d c g) (p : Profile N f)
    (a : EdgeJet d 3 M F) : Continuous (uncurry (edgeRow c g f F)) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  rcases le_or_gt (1/2) |b.2| with l|l
  · apply (continuousAt_const (y:=(0:ℂ))).congr
    filter_upwards [continuous_snd.continuousAt.eventually (p.off b.2 l)] with t j
    simp only [uncurry,edgeRow,j,Pi.zero_apply,zero_mul]
  have h : Continuous (fun t : ℝ × ℝ => t.1+c) := continuous_fst.add continuous_const
  rcases le_or_gt |b.1+c| (d+1) with t|t
  · have e : Continuous (fun v : ℝ × ℝ => point (v.1+c) v.2) := by unfold point;fun_prop
    have k := a.reg (point (b.1+c) b.2) (by rw [point_re];linarith) (by rw [point_im];linarith)
    exact (p.smooth.continuous.comp continuous_snd).continuousAt.mul
      ((u.cont.comp h).continuousAt.mul (k.continuousAt.comp (f:=fun v : ℝ × ℝ =>
        point (v.1+c) v.2) e.continuousAt))
  apply (continuousAt_const (y:=(0:ℂ))).congr
  filter_upwards [h.abs.continuousAt.eventually (lt_mem_nhds t)] with v j
  have e : g (v.1+c) = 0 := Classical.byContradiction fun q => (u.width _ q).not_gt j
  simp only [uncurry,edgeRow,cutSlice,e,zero_mul,mul_zero]

theorem EdgeWeight.patch (u : EdgeWeight d c g) (p : Profile N f)
    (a : EdgeJet d 3 M F) : Patch (4*N*(M * Real.exp 2)) (edgeRow c g f F) := by
  have := p.pos
  have := a.nonneg
  refine ⟨by positivity,u.continuous p a,fun y => ?_⟩
  rw [mul_assoc (4*N)]
  exact inner_product p (u.row a y)
end Herman
end
end ANNS.ChapterIII.Dynamics
