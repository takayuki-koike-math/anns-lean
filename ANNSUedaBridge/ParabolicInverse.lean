module

public import ANNSUedaBridge.ParabolicFactor

/-! # ANNS III.3.16. Linearizability dichotomy and the inverse tangent germ. -/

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

variable {F G f g u v b : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Parabolic
variable (p : Parabolic F k a)
include p

theorem inverse {H : Germ} (h : (H.e : ℂ → ℂ) = F) :
    Parabolic H.e.symm k (-a) := by
  obtain ⟨b,hb,t⟩ := p.contact
  obtain ⟨L,hL,u⟩ := Jet.precompose hb (H.inverse _ H.target) H.symm_zero
  have hh : H.multiplier = 1 := by rw [Germ.multiplier,h,p.first]
  rw [Koenigs.inverse_derivative,hh,inv_one,one_pow,one_mul,t] at u
  refine ⟨p.positive,(leading_iff (neg_ne_zero.mpr p.ne)).mpr
    ⟨fun w => -L w,hL.1.neg,congrArg Neg.neg u,?_⟩⟩
  filter_upwards [hL.2,H.e.open_target.mem_nhds H.target] with w hw hy
  rw [comp_apply,← h,H.e.right_inv hy,comp_apply,id_eq] at hw
  rw [mul_neg,← hw,neg_sub]

theorem represented : ∃ H : Germ, (H.e : ℂ → ℂ) = F ∧ Parabolic H.e.symm k (-a) := by
  obtain ⟨H,hH⟩ := Germ.represents p.analytic p.zero (p.first.trans_ne one_ne_zero)
  exact ⟨H,hH,p.inverse hH⟩

end Parabolic

theorem parabolic_iff (H : Germ) (hq : 0 < q) (hr : H.multiplier^q = 1) :
    (¬ H.Linearizable) ↔ ∃ k : ℕ, ∃ a : ℂ, Parabolic ((H.e : ℂ → ℂ)^[q]) k a := by
  rw [linearizable_iff,torsion_iff H hq hr]
  exact ⟨equation_259 H hr,fun ⟨_,_,p⟩ => p.nonidentity⟩

end
end ANNS.ChapterIII.Dynamics
