module

public import Oka.NormalizeCuspConductorOrder
public import Mathlib.Algebra.DualNumber

/-! The map to the ring of dual numbers given by the value and the derivative of a convergent germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open HolGerm


namespace Cuspidal

def jetValue (x : HolGerm ℂ) : DualNumber ℂ := (x.representative 0,deriv x.representative 0)

theorem jetValue_ofFun {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    jetValue (ofFun f h) = (f 0,deriv f 0) := by
  have e : (ofFun f h).representative =ᶠ[𝓝 0] f :=
    Germ.coe_eq.mp (representative_germ _)
  exact TrivSqZeroExt.ext e.self_of_nhds e.deriv_eq

theorem as_analytic (x : HolGerm ℂ) : ∃ (f : ℂ → ℂ) (h : AnalyticAt ℂ f 0), ofFun f h = x :=
  ⟨_,x.representative_analytic,Subtype.ext x.representative_germ⟩

def firstJet : HolGerm ℂ →+* DualNumber ℂ where
  toFun := jetValue
  map_zero' := by
    rw [show (0 : HolGerm ℂ) = ofFun (fun _ => 0) analyticAt_const from rfl,
      jetValue_ofFun,(hasDerivAt_const (0 : ℂ) (0 : ℂ)).deriv]
    rfl
  map_one' := by
    rw [show (1 : HolGerm ℂ) = ofFun (fun _ => 1) analyticAt_const from rfl,
      jetValue_ofFun,(hasDerivAt_const (0 : ℂ) (1 : ℂ)).deriv]
    rfl
  map_add' x y := by
    obtain ⟨f,hf,rfl⟩ := as_analytic x
    obtain ⟨g,hg,rfl⟩ := as_analytic y
    rw [show ofFun f hf + ofFun g hg = ofFun (f + g) (hf.add hg) from rfl,
      jetValue_ofFun,jetValue_ofFun,jetValue_ofFun,
      (hf.differentiableAt.hasDerivAt.add hg.differentiableAt.hasDerivAt).deriv]
    rfl
  map_mul' x y := by
    obtain ⟨f,hf,rfl⟩ := as_analytic x
    obtain ⟨g,hg,rfl⟩ := as_analytic y
    rw [show ofFun f hf * ofFun g hg = ofFun (f * g) (hf.mul hg) from rfl,
      jetValue_ofFun,jetValue_ofFun,jetValue_ofFun,
      (hf.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).deriv,add_comm]
    rfl

theorem firstJet_ofFun {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    firstJet (ofFun f h) = (f 0,deriv f 0) := jetValue_ofFun h

theorem firstJet_surjective : Function.Surjective firstJet := by
  rintro ⟨a,b⟩
  let f : ℂ → ℂ := fun z => a + b * z
  have h : AnalyticAt ℂ f 0 := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have d : HasDerivAt f b 0 := by
    simpa only [id_eq,mul_one,zero_mul,zero_add] using! (hasDerivAt_const (0 : ℂ) a).add
      ((hasDerivAt_const (0 : ℂ) b).mul (hasDerivAt_id (0 : ℂ)))
  exact ⟨ofFun f h,by rw [firstJet_ofFun,d.deriv]; simp [f]⟩

end Cuspidal
end Oka.Grauert.Normalize
