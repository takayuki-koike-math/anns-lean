module

public import ANNSUedaBridge.HermanMirrorSeam
public import ANNSUedaBridge.CylinderKernel

/-! # ANNS III.3.11. Restricting two horizontal derivatives to the support of a cutoff. -/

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
/-- Only horizontal derivatives within the support of the cutoff
are needed. The input away from the window is unrestricted. -/
structure InnerJet (N : ℝ) (f g h : ℝ → ℂ) : Prop where
  step : ∀ x, |x| < 1/2 → HasDerivAt f (g x) x
  next : ∀ x, |x| < 1/2 → HasDerivAt g (h x) x
  cont : ∀ x, |x| < 1/2 → ContinuousAt h x
  size : ∀ x, |x| < 1/2 → ‖f x‖ ≤ N
  first : ∀ x, |x| < 1/2 → ‖g x‖ ≤ N
  second : ∀ x, |x| < 1/2 → ‖h x‖ ≤ N

def outside (f : ℝ → ℂ) := ∀ x, 1/2 ≤ |x| → f =ᶠ[𝓝 x] 0

theorem outside.deriv_zero (e : outside f) (o : outside g) (p : 1/2 ≤ |x|) :
    HasDerivAt f (g x) x := by
  rw [(o x p).eq_of_nhds,Pi.zero_apply]
  exact (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq (e x p)

theorem InnerJet.window (a : InnerJet N f g h)
    (l : outside f) (p : outside g) (q : outside h) : Window f N := by
  have n : 0 ≤ N := (norm_nonneg _).trans (a.size 0 (by norm_num))
  refine ⟨fun x => ?_,fun x u => (l x u).eq_of_nhds,g,h,fun x => ?_,fun x => ?_,
    continuous_iff_continuousAt.mpr (fun x => ?_),fun x u => (p x u).eq_of_nhds,fun x => ?_⟩
  · rcases lt_or_ge |x| (1/2) with k|k
    · exact a.size x k
    rw [(l x k).eq_of_nhds,Pi.zero_apply,norm_zero]
    exact n
  · exact (lt_or_ge |x| (1/2)).elim (a.step x) (l.deriv_zero p)
  · exact (lt_or_ge |x| (1/2)).elim (a.next x) (p.deriv_zero q)
  · rcases lt_or_ge |x| (1/2) with k|k
    · exact a.cont x k
    exact continuousAt_const.congr (q x k).symm
  rcases lt_or_ge |x| (1/2) with k|k
  · exact a.second x k
  rw [(q x k).eq_of_nhds,Pi.zero_apply,norm_zero]
  exact n
end Herman
end
end ANNS.ChapterIII.Dynamics
