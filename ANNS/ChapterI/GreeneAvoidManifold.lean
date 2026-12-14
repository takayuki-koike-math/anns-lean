module

public import ANNS.ChapterI.GreeneAvoidance

/-! # Residual choices of thresholds in a countable family of cutoffs
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}

variable {n : ℕ} [ChartedSpace (Chart n) M] [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable [SecondCountableTopology M]

variable {ι : Type*}

/-- Generic coordinate projections of the parameter avoid a smooth map on an open set. -/
theorem avoid_open (s : Finset ι) (hs : n < s.card) (hu : IsOpen U)
    {a : M → s → ℝ} (ha : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ,s → ℝ) ∞ a U) :
    (restrictParameters s ⁻¹' (a '' U)ᶜ) ∈ residual (ι → ℝ) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  have hl (z : U) : ∃ K : Set M,z.val ∈ interior K ∧
      (restrictParameters s ⁻¹' (a '' K)ᶜ) ∈ residual (ι → ℝ) := by
    let e := chartAt (Chart n) z.val
    obtain ⟨K,hK,hx,h⟩ := exists_compact_subset (hu.inter e.open_source)
      (show z.val ∈ U ∩ e.source from ⟨z.property,mem_chart_source _ _⟩)
    have hc := h.trans inter_subset_right
    have ht := e.continuousOn.mono hc
    have hv : (a ∘ e.symm) '' (e '' K) = a '' K := by
      rw [image_image]
      exact image_congr (fun x he ↦ by rw [comp_apply,e.left_inv (hc he)])
    refine ⟨K,hx,?_⟩
    rw [← hv]
    apply avoid_level s hs (hK.image_of_continuousOn ht)
    have h' : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ,Chart n) ∞ e.symm (e '' K) :=
      contMDiffOn_chart_symm.mono (image_subset_iff.mpr fun _ h ↦ e.map_source (hc h))
    apply (contMDiffOn_iff_contDiffOn.mp (ha.comp h' ?_)).differentiableOn (by simp)
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_preimage,e.left_inv (hc hx)]
    exact (h hx).1
  choose L hL h using hl
  obtain ⟨t,ht,ht'⟩ := isOpen_iUnion_countable (fun i ↦ interior (L i)) (fun _ ↦ isOpen_interior)
  refine mem_of_superset (countable_bInter_mem ht |>.mpr (fun i _ ↦ h i)) ?_
  intro u hv
  rintro ⟨x,hx,he⟩
  have hm : x ∈ ⋃ i ∈ t,interior (L i) := by
    rw [ht']
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hL _⟩
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hm
  exact mem_iInter₂.mp hv i hi ⟨x,interior_subset hx',he⟩

end ANNS.GreeneWu
