module

public import ANNS.ChapterIII.PerezExteriorCollar
public import Mathlib.Analysis.Analytic.Composition

/-! # ANNS III.3.21(iii). The exterior composition is defined on a common collar -/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {f h : OpenPartialHomeomorph ℂ ℂ}

/-- Analyticity is only imposed on the finite parts of the exterior domains. -/
structure ExteriorHolomorphic (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ)
    : Prop extends Exterior K h where
  regular : AnalyticOnNhd ℂ h h.source
  inverse : AnalyticOnNhd ℂ h.symm h.target

/-- Pull back an open neighborhood of K along its local self-map. -/
theorem Exterior.map_collar (hh : Exterior K h) (hs : K ⊆ f.source) (hi : f '' K = K)
    {V : Set ℂ} (ho : IsOpen V) (hv : K ⊆ V) :
    ∃ r : ℝ, 1 < r ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r →
      h z ∈ f.source ∧ f (h z) ∉ K ∧ f (h z) ∈ V := by
  have hsub : K ⊆ f.source ∩ f ⁻¹' V :=
    subset_inter hs (image_subset_iff.mp (hi.subset.trans hv))
  obtain ⟨r,hr,ht⟩ := hh.outer_collar (f.isOpen_inter_preimage ho) hsub
  refine ⟨r,hr,fun z hz hz' => ?_⟩
  obtain ⟨hm,hv'⟩ := ht z hz hz'
  refine ⟨hm,fun hn => ?_,hv'⟩
  rw [← hi] at hn
  obtain ⟨w,hw,he⟩ := hn
  exact hh.avoids hz (f.injOn (hs hw) hm he ▸ hw)

/-- III.3.21(iii) in epsilon form. The representative of the external map
is an actual composition, well-defined on the entire open annulus. -/
theorem Exterior.lemma_3_21_iii (hh : Exterior K h) (hk : IsCompact K)
    (hn : K.Nonempty) (hs : K ⊆ f.source) (hi : f '' K = K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 1 < r ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r →
      z ∈ h.source ∧ h z ∈ f.source ∧ f (h z) ∈ h.target ∧
      1 < ‖h.symm (f (h z))‖ ∧ ‖h.symm (f (h z))‖ - 1 < ε := by
  obtain ⟨δ,hδ,hd⟩ := hh.lemma_3_21_ii hk hn hε
  obtain ⟨r,hr,ht⟩ := hh.map_collar hs hi isOpen_thickening (self_subset_thickening hδ _)
  refine ⟨r,hr,fun z hz hz' => ?_⟩
  obtain ⟨hf,ha,hb⟩ := ht z hz hz'
  exact ⟨hh.source_iff.mpr hz,hf,by rw [hh.target];exact ha,
    hd _ ha ((mem_thickening_iff_infDist_lt hn).mp hb)⟩

/-- On a sufficiently thin outside annulus the same composition is analytic.
The representative of h is not assumed to extend across the circle. -/
theorem ExteriorHolomorphic.analytic_annulus (hh : ExteriorHolomorphic K h)
    (hs : K ⊆ f.source) (hi : f '' K = K) (hf : AnalyticOnNhd ℂ f K) :
    ∃ r : ℝ, 1 < r ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r →
      AnalyticAt ℂ (fun u => h.symm (f (h u))) z ∧ 1 < ‖h.symm (f (h z))‖ := by
  let V := {z | AnalyticAt ℂ f z}
  have ho : IsOpen V := isOpen_iff_mem_nhds.mpr
    (fun x hx => (show AnalyticAt ℂ f x from hx).eventually_analyticAt)
  obtain ⟨r,hr,ha⟩ := hh.toExterior.outer_collar ho (show K ⊆ V from fun x hx => hf x hx)
  obtain ⟨s,hs',hb⟩ := hh.toExterior.map_collar hs hi isOpen_univ (subset_univ _)
  refine ⟨min r s,lt_min hr hs',fun z hz hz' => ?_⟩
  have hm := hb z hz (lt_min_iff.mp hz').2
  have h₁ := hh.regular z (hh.toExterior.source_iff.mpr hz)
  have h₂ : AnalyticAt ℂ f (h z) := ha z hz (lt_min_iff.mp hz').1
  have h₃ := hh.inverse (f (h z)) (by rw [hh.target];exact hm.2.1)
  have he := (h₃.comp h₂).comp h₁
  exact ⟨he, hh.toExterior.inverse_outside hm.2.1⟩

end ANNS.ChapterIII.Dynamics.Perez