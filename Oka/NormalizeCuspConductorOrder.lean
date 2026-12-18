module

public import Oka.NormalizeCuspConductor

/-! The conductor in the normalized cusp is (t²), with a square-zero class t modulo it and a unique first-order obstruction to descent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Polynomial HolGerm Third


namespace Cuspidal

abbrev parameter : weakRing := weakClass Cusp.weak_ratio

theorem parameter_out : parameter ∉ Conductor.upper regularRing weakRing :=
  fun h => Cusp.ratio_not_regular (Conductor.upper_range _ _ h)

theorem square_in : parameter ^ 2 ∈ Conductor.upper regularRing weakRing := by
  have h : AnalyticAt ℂ (fun t : ℂ => t ^ 2) 0 := analyticAt_id.pow 2
  have e : Cusp.parametrization.pullEquiv (parameter ^ 2) = ofFun _ h := by
    rw [map_pow,parameter,Cusp.weak_ratio_value]
    rfl
  rw [upper_derivative h e]
  exact ⟨by simp,by simpa using! (hasDerivAt_id' (0 : ℂ)).pow 2⟩

theorem upper_principal :
    Conductor.upper regularRing weakRing = Ideal.span {parameter ^ 2} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (singleton_subset_iff.mpr square_in))
  intro x hx
  obtain ⟨f,hf,e⟩ := parameter_representative x
  obtain ⟨h0,d⟩ := (upper_derivative hf e).mp hx
  obtain ⟨g,hg,t⟩ := square_factor hf d
  rw [Ideal.mem_span_singleton]
  refine ⟨Cusp.parametrization.pullEquiv.symm (ofFun g hg),Cusp.parametrization.pullEquiv.injective ?_⟩
  rw [e,map_mul,map_pow,RingEquiv.apply_symm_apply,parameter,Cusp.weak_ratio_value]
  apply Subtype.ext
  exact Germ.coe_eq.mpr (show f =ᶠ[𝓝 0] fun z => z ^ 2 * g z from
    Eventually.of_forall fun z => by rw [t z,h0,zero_add])

theorem conductor_nilpotent :
    ∃ x : weakRing ⧸ Conductor.upper regularRing weakRing, x ≠ 0 ∧ x ^ 2 = 0 :=
  ⟨Ideal.Quotient.mk _ parameter,fun h => parameter_out (Ideal.Quotient.eq_zero_iff_mem.mp h),
    by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact square_in⟩

def constant (b : ℂ) : weakRing :=
  Cusp.parametrization.pullEquiv.symm (ofFun (fun _ => b) analyticAt_const)

theorem subtract_iff {x : weakRing} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (e : Cusp.parametrization.pullEquiv x = ofFun f hf) (b : ℂ) :
    x - constant b * parameter ∈ Set.range (algebraMap regularRing weakRing) ↔ deriv f 0 = b := by
  let g : ℂ → ℂ := fun t => f t - b * t
  have hg : AnalyticAt ℂ g 0 := hf.sub (analyticAt_const.mul analyticAt_id)
  have i : Cusp.parametrization.pullEquiv (x - constant b * parameter) = ofFun _ hg := by
    rw [map_sub,map_mul,e,constant,RingEquiv.apply_symm_apply,parameter,Cusp.weak_ratio_value]
    rfl
  have t : HasDerivAt g (deriv f 0 - b) 0 := by
    simpa [g] using! hf.differentiableAt.hasDerivAt.sub
      ((hasDerivAt_const (0 : ℂ) b).mul (hasDerivAt_id (0 : ℂ)))
  rw [regular_germ hg i]
  exact ⟨fun h => sub_eq_zero.mp (t.unique h),fun h => by rw [h,sub_self] at t; exact t⟩

theorem first_order (x : weakRing) :
    ∃! b : ℂ, x - constant b * parameter ∈ Set.range (algebraMap regularRing weakRing) := by
  obtain ⟨f,hf,e⟩ := parameter_representative x
  exact ⟨deriv f 0,(subtract_iff hf e _).mpr rfl,fun b h => ((subtract_iff hf e b).mp h).symm⟩

end Cuspidal
end Oka.Grauert.Normalize
