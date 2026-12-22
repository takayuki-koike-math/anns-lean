module

public import ANNSUedaBridge.HermanRowsProduct

/-! # ANNS III.3.11. A compact horizontal window from purely local bounds. -/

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
theorem inner_product {p : ℝ → ℂ} (b : Profile M p) (a : InnerJet N f g h) :
    Window (p*f) (4*M*N) := by
  have hd := (contDiff_infty_iff_deriv.mp b.smooth).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  have df := (contDiff_infty_iff_deriv.mp b.smooth).1
  have dd := (contDiff_infty_iff_deriv.mp hd).1
  have s : InnerJet M p (deriv p) (deriv (deriv p)) :=
    ⟨fun x _ => (df x).hasDerivAt,fun x _ => (dd x).hasDerivAt,
      fun _ _ => he.continuous.continuousAt,fun x _ => b.value x,fun x _ => b.first x,
      fun x _ => b.second x⟩
  apply (s.multiply a).window
  all_goals
    intro x l
    filter_upwards [b.off x l,profile_deriv b.off x l,
      profile_deriv (profile_deriv b.off) x l] with y o u v
    simp only [dprod,Pi.zero_apply,Pi.mul_apply,Pi.add_apply,o,u,v,zero_mul,add_zero]
end Herman
end
end ANNS.ChapterIII.Dynamics
