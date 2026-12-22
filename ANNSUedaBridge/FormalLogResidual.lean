module

public import ANNSUedaBridge.FormalCorrections

/-! # ANNS IV.6.15, arbitrary dimension. The additive residual lies in the original ideal power -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

variable {F : Completed P J} {i j : I}
    {s : Lift (F.frame 0) i} {t : Lift (F.frame 0) j}

namespace Correction
variable (u : Correction s n) (v : Correction t n)

def residual : X → ℂ := s.logarithm t - (u.log - v.log)

theorem residual_hol (hu : x ∈ u.high.V) (hv : x ∈ v.high.V)
    (b : Lift.small (s.ratio t x)) : L.Good (u.residual v) x :=
  good_sub (s.log_hol t (u.sub hu) (v.sub hv) b) (good_sub (u.regular hu) (v.regular hv))

theorem exp_residual (hu : x ∈ u.high.V) (hv : x ∈ v.high.V) :
    Complex.exp (u.residual v x) = u.high.ratio v.high x := by
  rw [residual,Pi.sub_apply,Pi.sub_apply,Complex.exp_sub,Complex.exp_sub,u.exp hu,v.exp hv,
    s.exp_log t (u.sub hu) (v.sub hv),Lift.ratio_at,Lift.ratio_at]
  have h₁ := s.ne _ (u.sub hu)
  have h₂ := t.ne _ (v.sub hv)
  have h₃ := u.high.ne _ hu
  have h₄ := v.high.ne _ hv
  field_simp

theorem residual_mem (hx : x ∈ J.support) (hu : x ∈ u.high.V) (hv : x ∈ v.high.V)
    (b : Lift.small (s.ratio t x)) :
    germ L x (u.residual v) ∈ (J.atPoint x)^(n+1) := by
  have h := u.residual_hol v hu hv b
  have z : u.residual v x = 0 := by
    rw [residual,Pi.sub_apply,Pi.sub_apply,u.zero hx hu,v.zero hx hv,
      s.log_zero t hx (u.sub hu) (v.sub hv),sub_zero,sub_zero]
  rw [← exp_congruence h z]
  have k : (Complex.exp ∘ u.residual v) =ᶠ[𝓝 x] u.high.ratio v.high := by
    filter_upwards [u.high.V.isOpen.mem_nhds hu,v.high.V.isOpen.mem_nhds hv] with y hy hy'
    exact u.exp_residual v hy hy'
  rw [germ_congr (good_exp h) k]
  exact Ideal.Quotient.eq.mp ((u.high.ratio_order v.high hx hu hv).trans (map_one (proj J n x)).symm)

end Correction
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
