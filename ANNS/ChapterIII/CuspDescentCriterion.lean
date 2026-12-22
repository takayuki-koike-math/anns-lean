module

public import Oka.NormalizeCusp
public import Oka.NormalizeCuspDescent

/-! # III.2.168. The image of pullback to the normalization and a continuous weak function -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1420000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization

open Set Filter Oka Oka.Third Oka.HolGerm Oka.Grauert.Normalize
open Oka.Grauert.Normalize.Cuspidal
open scoped Topology

/-- Pullback on the quotient of ambient holomorphic germs by the cusp ideal. -/
def pull : regularRing →+* HolGerm ℂ :=
  Cusp.parametrization.pullEquiv.toRingHom.comp (algebraMap regularRing weakRing)

theorem range_iff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ofFun f hf ∈ Set.range pull ↔ HasDerivAt f 0 0 := by
  constructor
  · rintro ⟨r,h⟩
    exact (regular_germ (x := algebraMap regularRing weakRing r) hf h).mp ⟨r,rfl⟩
  · intro h
    let x := Cusp.parametrization.pullEquiv.symm (ofFun f hf)
    have e : Cusp.parametrization.pullEquiv x = ofFun f hf :=
      Cusp.parametrization.pullEquiv.apply_symm_apply _
    obtain ⟨r,hr⟩ := (regular_germ hf e).mpr h
    exact ⟨r,(congrArg Cusp.parametrization.pullEquiv hr).trans e⟩

theorem normalization : Oka.Grauert.Normalize.IsNormalization morphism := recognized

theorem formula (t : Cusp.line) : (parametrization t).val = (t.val ^ 2,t.val ^ 3) := rfl

def parameter : Cusp.curve → ℂ := Cusp.ratio ∘ Subtype.val

theorem inverse (t : ℂ) : parameter (Cusp.point t) = t := Cusp.left t

theorem continuous : Continuous parameter :=
  continuous_subtypeVal.comp Cusp.homeo.symm.continuous

theorem regular_part (x : Cusp.curve) (hx : x ∈ reg target) : Hol target x parameter :=
  (subspace_hol analytic x _).mpr
    ⟨Cusp.ratio,Cusp.ratio_analytic ((part_iff x).mpr ((regular x).mp hx)),EventuallyEq.rfl⟩

theorem weak (x : Cusp.curve) : Weak target x parameter := by
  have b := (continuous.tendsto x).norm.eventually
    (gt_mem_nhds (show ‖parameter x‖ < ‖parameter x‖ + 1 from lt_add_one _))
  refine ⟨‖parameter x‖ + 1,add_nonneg (norm_nonneg _) zero_le_one,?_⟩
  filter_upwards [b] with y hy hr
  exact ⟨regular_part y hr,le_of_lt hy⟩

theorem not_holomorphic : ¬ Hol target origin parameter := by
  intro h
  obtain ⟨g,hg,e⟩ := (subspace_hol analytic origin _).mp h
  have c : Continuous Cusp.point :=
    (continuous_iff_continuousAt.mpr fun x ↦ (Cusp.param_analytic x).continuousAt).subtype_mk _
  have d : Tendsto Cusp.point (𝓝 0) (𝓝 origin) := by
    have h0 : Cusp.point 0 = origin := Subtype.ext Cusp.param_zero
    exact h0 ▸ c.tendsto 0
  have w : id =ᶠ[𝓝 (0 : ℂ)] g ∘ Cusp.param := by
    filter_upwards [d.eventually e] with t ht
    exact (inverse t).symm.trans ht
  have z := (analytic_descent (analyticAt_id : AnalyticAt ℂ id (0 : ℂ))).mp ⟨g,hg,w⟩
  exact one_ne_zero ((hasDerivAt_id (0 : ℂ)).unique z)

theorem continuous_weak_not_holomorphic :
    Continuous parameter ∧ (∀ x, Weak target x parameter) ∧ ¬ Hol target origin parameter :=
  ⟨continuous,weak,not_holomorphic⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization


