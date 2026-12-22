module

public import ANNS.ChapterIII.CuspRingedParametrization

/-! # III.2.168. Holomorphic germs in the parameter identify the actual stalk on the line -/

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

def point (t : ℂ) : Oka.Cusp.line := ⟨t,mem_univ _⟩

theorem tends : Tendsto point (𝓝 0) (𝓝 (point 0)) :=
  (continuous_id.subtype_mk (fun t : ℂ ↦ mem_univ t)).tendsto 0

theorem parameter_stalk :
    ∃ e : baseStalk source (point 0) ≃+* HolGerm ℂ, ∀ (U : Opens Oka.Cusp.line)
      (h : point 0 ∈ U) (s : Coeff source.R U),
      (e (germ source.R h s)).val = ((sectionFn source U s ∘ point) : Germ (𝓝 (0 : ℂ)) ℂ) := by
  have hj : Tendsto point (𝓝 0) (𝓝[univ] (point 0)) := by
    rw [nhdsWithin_univ]
    exact tends
  have hk : Tendsto Subtype.val (𝓝[univ] (point 0)) (𝓝 (0 : ℂ)) := by
    rw [nhdsWithin_univ]
    exact continuous_subtypeVal.tendsto (point 0)
  apply (baseTest source).equiv hj hk EventuallyEq.rfl (Oka.holSubring ℂ).subtype
    Subtype.val_injective
  · intro U h s
    obtain ⟨g,hg,e⟩ := (subspace_hol Oka.Cusp.finite.space (point 0) _).mp
      (sectionFn_hol (A := source) s h)
    exact ⟨ofFun g hg,Germ.coe_eq.mpr (tends.eventually e.symm)⟩
  intro a
  obtain ⟨g,hg,e⟩ := a.property
  have k : Hol source (point 0) (g ∘ Subtype.val) :=
    (subspace_hol Oka.Cusp.finite.space (point 0) _).mpr ⟨g,hg,EventuallyEq.rfl⟩
  obtain ⟨U,h,s,t⟩ := k
  refine ⟨U,h,s,e.symm.trans (Germ.coe_eq.mpr ?_)⟩
  filter_upwards [tends.eventually (U.isOpen.mem_nhds h)] with z hz
  change g z = sectionFn source U s (point z)
  rw [sectionFn_apply _ hz,t]
  rfl

abbrev atZero := parameter_stalk.choose

theorem atZero_germ {U : Opens Oka.Cusp.line} (h : point 0 ∈ U) (s : Coeff source.R U) :
    (atZero (germ source.R h s)).val = ((sectionFn source U s ∘ point) : Germ (𝓝 (0 : ℂ)) ℂ) :=
  parameter_stalk.choose_spec U h s

def stalk : ComplexGeometry.LocalRing affineLine (point 0) ≃+* HolGerm ℂ :=
  (OkaSpace.atStalk lineModel (point 0)).trans atZero

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization

