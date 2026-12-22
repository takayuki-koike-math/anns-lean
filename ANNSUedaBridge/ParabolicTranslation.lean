module

public import ANNSUedaBridge.ParabolicChange

/-! # ANNS III.3.16. Translation up to a holomorphic error vanishing at the origin. -/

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

/-- This identity holds without any asymptotic convention. -/
theorem step_eq (hw : w ≠ 0) (k : ℕ) (a t : ℂ) :
    zeta k a (w * (1 + w^k * t)) = zeta k a w +
      center k a * t * dslope (tailPower k) 0 (w^k * t) := by
  have s : zeta k a (w * (1 + w^k * t)) =
      zeta k a w * tailPower k (w^k * t) := by
    simp only [zeta,tailPower,mul_pow,div_eq_mul_inv,mul_inv, mul_assoc]
  rw [s,tail_eq,mul_add,mul_one]
  congr 1
  rw [zeta]
  field_simp

/-- The error in the translation law is a holomorphic germ vanishing at zero. -/
theorem translation (p : Parabolic F k a) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧ ∀ᶠ w in 𝓝[≠] (0:ℂ),
      zeta k a (F w) = zeta k a w + 1 + E w := by
  obtain ⟨b,hb,t,e⟩ := p.factor
  let v := fun w : ℂ => w^k * b w
  have hv : AnalyticAt ℂ v 0 := (analyticAt_id.pow k).mul hb
  have h0 : v 0 = 0 := by simp [v,zero_pow p.positive.ne']
  have ha : AnalyticAt ℂ (dslope (tailPower k) 0) (v 0) := by
    rw [h0]
    exact (tail_analytic k).dslope _
  refine ⟨fun w => center k a * b w * dslope (tailPower k) 0 (v w) - 1,
    ((analyticAt_const.mul hb).mul (ha.comp hv)).sub analyticAt_const,?_,?_⟩
  · simp only [t,h0,dslope_same,tail_first,center_mul p.positive p.ne,sub_self]
  filter_upwards [self_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds] with w hw he
  rw [he,step_eq (show w ≠ 0 from hw)]
  unfold v
  ring

end Parabolic
end
end ANNS.ChapterIII.Dynamics
