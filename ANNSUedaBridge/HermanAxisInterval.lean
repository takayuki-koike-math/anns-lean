module

public import ANNSUedaBridge.HermanPhysicalOrbit

/-! # ANNS III.3.11. Rescaling an increasing analytic real parameter to the unit interval. -/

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
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def axisInterval (A : ℝ) (B : ℂ → ℂ) (x : ℝ) : ℝ := (B (↑(x*A):ℂ)).re

theorem Spacious.interval_bounds (a : Spacious A d r) (i : t ∈ Icc (0:ℝ) 1) :
    0 ≤ t*A ∧ t*A ≤ A :=
  ⟨mul_nonneg i.1 a.pos.le,mul_le_of_le_one_left a.pos.le i.2⟩

theorem Spacious.interval_smooth (a : Spacious A d r)
    (u : AnalyticAt ℝ (fun x : ℝ => (B x).re) (t*A))
    (p : 0 < deriv (fun x : ℝ => (B x).re) (t*A)) :
    AnalyticAt ℝ (axisInterval A B) t ∧ 0 < deriv (axisInterval A B) t := by
  refine ⟨u.comp (f:=fun x => x*A) (analyticAt_id.mul analyticAt_const),?_⟩
  have b := u.differentiableAt.hasDerivAt.comp t ((hasDerivAt_id' t).mul_const A)
  rw [one_mul] at b
  exact (mul_pos p a.pos).trans_eq b.deriv.symm
end Herman
end
end ANNS.ChapterIII.Dynamics
