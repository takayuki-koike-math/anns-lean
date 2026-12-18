module

public import ANNS.ChapterIII.TranslatingSheets

/-! # ANNS III.2.44. A local sheet as a retract between two open neighbourhoods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

open TopologicalSpace

structure SheetWindow (π : V → B) (Z : Set V) (a : V) where
  source : Opens V
  base : Opens B
  sectionMap : B → V
  point : a ∈ source
  hol : AnalyticOnNhd ℂ π source
  hol_section : AnalyticOnNhd ℂ sectionMap base
  maps : MapsTo π source base
  inside : MapsTo sectionMap base source
  lands : MapsTo sectionMap base Z
  left : ∀ z ∈ source, z ∈ Z → sectionMap (π z) = z
  right : ∀ y ∈ base, π (sectionMap y) = y

theorem LocalSheet.window [CompleteSpace V] [CompleteSpace B] (h : LocalSheet π Z a) : Nonempty (SheetWindow π Z a) := by
  obtain ⟨hf,s,hs,he,hu,hv⟩ := h
  obtain ⟨N,hN,oN,ha⟩ := mem_nhds_iff.mp (hf.eventually_analyticAt.and hv)
  obtain ⟨U,hU,oU,hb⟩ := mem_nhds_iff.mp (hs.eventually_analyticAt.and
    (hu.and (hs.continuousAt.eventually (oN.eventually_mem (he.symm ▸ ha)))))
  have ho : IsOpen (N ∩ π ⁻¹' U) := by
    refine isOpen_iff_mem_nhds.mpr fun z hz ↦ inter_mem (oN.mem_nhds hz.1) ?_
    exact (hN hz.1).1.continuousAt (oU.mem_nhds hz.2)
  refine ⟨⟨⟨N ∩ π ⁻¹' U,ho⟩,⟨U,oU⟩,s,⟨ha,hb⟩,fun _ hz ↦ (hN hz.1).1,
    fun _ hy ↦ (hU hy).1,fun _ hz ↦ hz.2,?_,fun _ hy ↦ (hU hy).2.1.1,
    fun _ hz ↦ (hN hz.1).2,fun _ hy ↦ (hU hy).2.1.2⟩⟩
  intro y hy
  exact ⟨(hU hy).2.2,show π (s y) ∈ U from (hU hy).2.1.2.symm ▸ hy⟩

end ANNS.ChapterIII.Parametrization
