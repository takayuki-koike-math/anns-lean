module

public import ANNS.ChapterIII.CuspParameterStalk

/-! # III.2.168(i). Image of the pullback on the original locally ringed space stalks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Set Filter Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Grauert.Normalize
open Oka.Grauert.Normalize.Cuspidal Oka.Transfer
open scoped Topology
open Oka.Grauert.StalkRing Oka.HolGerm
open Oka (HolGerm)

abbrev center : Oka.Cusp.curve := parametrization (point 0)

theorem center_eq : center = origin := Subtype.ext Oka.Cusp.param_zero

/-- Composition with the genuine ANNS local ring map at t = 0. -/
def pullback : ComplexGeometry.LocalRing curve center →+* HolGerm ℂ :=
  stalk.toRingHom.comp (ν.val.stalkMap (point 0)).hom

abbrev baseRing := OkaSpace.atStalk curveModel center

theorem pullback_formula {U : Opens Oka.Cusp.curve} (h : center ∈ U) (s : Coeff target.R U) :
    (pullback (baseRing.symm (germ target.R h s))).val =
      ((sectionFn target U s ∘ parametrization ∘ point) : Germ (𝓝 (0 : ℂ)) ℂ) := by
  have j : point 0 ∈ pre parametrization U := h
  have e : arrow.stalkMap (point 0) (germ target.R h s) =
      germ source.R j (Oka.Transfer.pull morphism.ringMap U s) :=
    RegularSequence.pullAt_germ arrow.lift (point 0) h s
  have d := OkaSpace.map_stalk arrow (point 0) (baseRing.symm (germ target.R h s))
  change _ = arrow.stalkMap (point 0) (baseRing (baseRing.symm (germ target.R h s))) at d
  rw [RingEquiv.apply_symm_apply,e] at d
  refine (congrArg (fun a ↦ (atZero a).val) d).trans ((atZero_germ j _).trans ?_)
  apply Germ.coe_eq.mpr
  filter_upwards [tends.eventually ((pre parametrization U).isOpen.mem_nhds j)] with t ht
  change sectionFn source _ _ (point t) = sectionFn target _ _ (parametrization (point t))
  rw [sectionFn_apply (A := source) _ (show point t ∈ pre parametrization U from ht),
    sectionFn_apply (A := target) _ (show parametrization (point t) ∈ U from ht)]
  exact morphism.ev _ _

/-- For a convergent series the linear term vanishes precisely on the image. -/
theorem stalk_range {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ofFun f hf ∈ Set.range pullback ↔ HasDerivAt f 0 0 := by
  have t : Tendsto (parametrization ∘ point) (𝓝 0) (𝓝 center) :=
    (Oka.Cusp.homeo.continuous.tendsto (point 0)).comp tends
  rw [← analytic_descent hf]
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨U,_,h,s,hs⟩ := StalkRing.repr (baseRing z) (show center ∈ (⊤ : Opens Oka.Cusp.curve) from trivial)
    obtain ⟨g,hg,eq⟩ := (subspace_hol Cuspidal.analytic center _).mp (sectionFn_hol (A := target) s h)
    have d := pullback_formula h s
    change germ target.R h s = baseRing z at hs
    rw [hs,RingEquiv.symm_apply_apply,e] at d
    refine ⟨g,?_,(Germ.coe_eq.mp d).trans (t.eventually eq)⟩
    rw [center_eq] at hg
    exact hg
  · rintro ⟨g,hg,e⟩
    have l : Hol target center (g ∘ Subtype.val) := by
      rw [center_eq]
      exact (subspace_hol Cuspidal.analytic origin _).mpr ⟨g,hg,EventuallyEq.rfl⟩
    obtain ⟨U,h,s,r⟩ := l
    refine ⟨baseRing.symm (germ target.R h s),Subtype.ext ((pullback_formula h s).trans ?_)⟩
    apply Germ.coe_eq.mpr
    filter_upwards [t.eventually (U.isOpen.mem_nhds h),e] with z hz he
    change sectionFn target U s (parametrization (point z)) = f z
    rw [sectionFn_apply (A := target) _ (show parametrization (point z) ∈ U from hz),r]
    exact he.symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization
