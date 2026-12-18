module

public import Oka.NormalizeCuspDivision
public import Oka.Cusp
public import Oka.StructureSheaf

/-! Analytic descent through the cusp is equivalent to a vanishing first derivative. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Polynomial HolGerm Third


namespace Cuspidal

theorem parametrization_deriv : HasDerivAt Cusp.param 0 0 := by
  have h₂ : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 := by
    simpa using! (hasDerivAt_id' (0 : ℂ)).pow 2
  have h₃ : HasDerivAt (fun t : ℂ => t ^ 3) 0 0 := by
    simpa using! (hasDerivAt_id' (0 : ℂ)).pow 3
  exact h₂.prodMk h₃

theorem pull_deriv {g : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    HasDerivAt (g ∘ Cusp.param) 0 0 := by
  have hd := (show AnalyticAt ℂ g (Cusp.param 0) by rwa [Cusp.param_zero]).differentiableAt.hasFDerivAt
  simpa only [map_zero] using hd.comp_hasDerivAt (0 : ℂ) parametrization_deriv

theorem square_factor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hd : HasDerivAt f 0 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ t, f t = f 0 + t ^ 2 * g t := by
  refine ⟨dslope (dslope f 0) 0,(hf.dslope 0).dslope 0,fun t => ?_⟩
  have a := sub_smul_dslope f 0 t
  have b := sub_smul_dslope (dslope f 0) 0 t
  rw [sub_zero,smul_eq_mul] at a
  rw [sub_zero,smul_eq_mul,dslope_same,hd.deriv,sub_zero] at b
  rw [pow_two,mul_assoc,b,a]
  ring

theorem analytic_descent {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    (∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝 0] g ∘ Cusp.param) ↔
      HasDerivAt f 0 0 := by
  refine ⟨?_,fun d => ?_⟩
  · rintro ⟨g,hg,e⟩
    exact (pull_deriv hg).congr_of_eventuallyEq e
  obtain ⟨h,hh,e⟩ := square_factor hf d
  obtain ⟨a,b,ha,hb,k⟩ := even_odd hh
  refine ⟨fun z => f 0 + z.1 * a z.1 + z.2 * b z.1,
    (analyticAt_const.add (analyticAt_fst.mul (ha.comp_of_eq analyticAt_fst rfl))).add
      (analyticAt_snd.mul (hb.comp_of_eq analyticAt_fst rfl)),?_⟩
  filter_upwards [k] with t ht
  change f t = f 0 + t ^ 2 * a (t ^ 2) + t ^ 3 * b (t ^ 2)
  rw [e t,ht]
  ring

abbrev regularRing := LocalRing Cusp.curve 0
abbrev weakRing := WeakLocal Cusp.curve 0

theorem regular_germ {x : weakRing} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (e : Cusp.parametrization.pullEquiv x = ofFun f hf) :
    x ∈ Set.range (algebraMap regularRing weakRing) ↔ HasDerivAt f 0 0 := by
  rw [← analytic_descent hf]
  constructor
  · rintro ⟨r,rfl⟩
    obtain ⟨g,hg,rfl⟩ := Third.residue_surj r
    rw [Cusp.parametrization.regular_value hg] at e
    exact ⟨g,hg,Germ.coe_eq.mp (congrArg Subtype.val e.symm)⟩
  rintro ⟨g,hg,t⟩
  refine ⟨Third.residue _ 0 (germAt g 0 hg),Cusp.parametrization.pullEquiv.injective ?_⟩
  rw [e,Cusp.parametrization.regular_value hg]
  exact Subtype.ext (Germ.coe_eq.mpr t.symm)

end Cuspidal
end Oka.Grauert.Normalize
