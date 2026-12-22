module

public import ANNSUedaBridge.CollarChart

/-! # ANNS III.3.12. The other fixed point bounds every uniform chart radius. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}


theorem quadratic_bound (u : ‖μ‖ = 1) (h : ‖z‖ ≤ 1) :
    ‖μ*z + z^2‖ ≤ 2*‖z‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,u]
  nlinarith [norm_nonneg z]

theorem quadratic_class (u : ‖μ‖ = 1) :
    BoundedGerm μ (fun z => μ*z+z^2) := by
  refine ⟨fun z _ => by fun_prop,by simp,?_,fun z hz => ?_⟩
  · simpa using! (((hasDerivAt_id' (0:ℂ)).const_mul μ).add ((hasDerivAt_id' (0:ℂ)).pow 2)).deriv
  · have h := mem_closedBall_zero_iff.mp hz
    exact (quadratic_bound u h).trans (by linarith)

theorem Good.obstruction (d : Good μ r) (u : ‖μ‖ = 1) (m : μ ≠ 1) :
    r/2 ≤ ‖1-μ‖ := by
  by_contra! h
  obtain ⟨H,p⟩ := d.chart _ (quadratic_class u)
  have t := p.equation d.pos (fun w hw => ⟨by fun_prop,
    quadratic_bound u (by linarith [d.small])⟩) h
  rw [show μ*(1-μ)+(1-μ)^2 = 1-μ by ring] at t
  have hn := p.no_zero (show ‖1-μ‖ < r by linarith [d.pos]) (sub_ne_zero.mpr m.symm)
  exact m (mul_right_cancel₀ hn (t.symm.trans (one_mul _).symm))


end Renormalization
end
end ANNS.ChapterIII.Dynamics
