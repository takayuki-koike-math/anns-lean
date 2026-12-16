module

public import ANNS.ChapterIII.VanishingIdeal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.DSlope

/-! # ANNS III.1.38. The three possible stalk ideals on a complex domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Vanishing
open Filter Set
open scoped Topology
open Oka.AnalyticSheaf Holomorphic Coherence
open Oka (HolGerm germAt)
variable {Ω : Opens ℂ} {p : Ω} {S : Set ℂ}

theorem idealAt_outside (h : ∀ᶠ z in 𝓝 p.val, z ∉ S) : idealAt S p = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  refine mem_idealAt_iff.mpr ⟨fun _ ↦ 1,analyticAt_const,rfl,?_⟩
  filter_upwards [h] with z hz
  exact fun hs ↦ (hz hs).elim

theorem idealAt_cluster (h : ∃ᶠ z in 𝓝[≠] p.val, z ∈ S) : idealAt S p = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨f,hf,rfl,e⟩ := mem_idealAt_iff.mp hg
  have fr : ∃ᶠ z in 𝓝[≠] p.val, f z = 0 :=
    (h.and_eventually (e.filter_mono nhdsWithin_le_nhds)).mono (fun _ a ↦ a.2 a.1)
  rw [Ideal.mem_bot]
  exact Oka.germAt_congr hf (analyticAt_const (v := (0 : ℂ)))
    (hf.frequently_zero_iff_eventually_zero.mp fr)

/-- The coordinate centered at a, regarded as a germ there. -/
def parameter (a : ℂ) := germAt (fun z ↦ z - a) a (analyticAt_id.sub analyticAt_const)

theorem idealAt_isolated (hp : p.val ∈ S) (h : ∀ᶠ z in 𝓝 p.val, z ∈ S → z = p.val) :
    idealAt S p = Ideal.span {parameter p.val} := by
  apply le_antisymm
  · intro g hg
    obtain ⟨f,hf,rfl,e⟩ := mem_idealAt_iff.mp hg
    have hz := e.self_of_nhds hp
    apply Ideal.mem_span_singleton.mpr
    refine ⟨germAt (dslope f p.val) p.val (hf.dslope p.val),?_⟩
    refine Oka.germAt_congr hf
      ((analyticAt_id.sub analyticAt_const).mul (hf.dslope p.val)) ?_
    exact Eventually.of_forall fun z ↦ (sub_smul_dslope_of_zero hz z).symm
  · apply Ideal.span_le.mpr
    rintro g (rfl : g = parameter p.val)
    refine mem_idealAt_iff.mpr ⟨_,_,rfl,?_⟩
    filter_upwards [h] with z hz
    exact fun hs ↦ sub_eq_zero.mpr (hz hs)

theorem not_finiteAt (hS : IsClosed S) (hz : idealAt S p = ⊥)
    (he : p.val ∈ closure Sᶜ) : ¬ FiniteAt (vanish Ω S) p := by
  intro h
  obtain ⟨V,hv,e⟩ := h.zero_near ((idealAt_bot_iff S p).mp hz)
  obtain ⟨z,⟨q,hq,rfl⟩,hc⟩ := mem_closure_iff.mp he (ambientOpen Ω V)
    (ambientOpen Ω V).isOpen (ambientPoint hv).property
  have ht : idealAt S q = ⊤ := idealAt_outside (hS.isOpen_compl.eventually_mem hc)
  exact top_ne_bot (ht.symm.trans ((idealAt_bot_iff S q).mpr (e q hq)))

abbrev plane := (⊤ : Opens ℂ)
abbrev pt (a : ℂ) : plane := ⟨a,trivial⟩

theorem entire_zero {a : ℂ} (h : ∃ᶠ z in 𝓝[≠] a, z ∈ S) (s : Sec (vanish plane S) ⊤) :
    s = 0 := by
  let f := (inc plane S).val.app (op ⊤) s
  let g := functionOfSection plane ⊤ (E := ℂ) f
  have hg : AnalyticOnNhd ℂ g univ := by
    simpa only [ambientOpen_top,plane,Opens.coe_top] using
      (functionOfSection_analytic plane ⊤ (E := ℂ) f)
  have ge : ∃ᶠ z in 𝓝[≠] a, g z = 0 :=
    h.mono fun z hz ↦ (functionOfSection_value plane ⊤ f ⟨pt z,trivial⟩).trans
      (vanishes S s ⟨pt z,trivial⟩ hz)
  have e := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ a) ge
  apply Oka.SiteSections.kernelInclusion_injective (restrictionMorphism
    (E := ℂ) plane (Subtype.val ⁻¹' S)) ⊤
  change f = (inc plane S).val.app (op ⊤) 0
  rw [map_zero]
  apply section_ext_value
  intro x
  exact (functionOfSection_value plane ⊤ f x).symm.trans (e (mem_univ _))

end ANNS.ChapterIII.Vanishing
