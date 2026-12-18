module

public import ANNS.ChapterIII.AnalyticIn
public import ANNS.ChapterIII.NoncoherentIdeals

/-! # ANNS III.2.32. The identity theorem for a finite system of local equations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace PlaneAnalytic

open ANNS.ChapterIII.Vanishing
variable {D L : Set ℂ} {a : ℂ}

theorem interior_of_accumulation (h : line.AnalyticIn D L) (ha : a ∈ D)
    (hf : ∃ᶠ z in 𝓝[≠] a, z ∈ L) : a ∈ interior L := by
  obtain ⟨U,hu,r,s,hs⟩ := h a ha
  have hr : ∀ i, ∀ᶠ z in 𝓝 a, Atlas.extend (s i) z = 0 := by
    intro i
    apply (line_good.mp (extend_good (s i) hu)).frequently_zero_iff_eventually_zero.mp
    refine (hf.and_eventually (mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hu))).mono ?_
    rintro z ⟨hz,hz'⟩
    exact (extend_eq (s i) ⟨z,hz'⟩).trans ((hs ⟨z,hz'⟩).mp hz i)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [U.isOpen.mem_nhds hu,Filter.eventually_all.mpr hr] with z hz ht
  exact (hs ⟨z,hz⟩).mpr fun i ↦ (extend_eq (s i) ⟨z,hz⟩).symm.trans (ht i)

theorem propagation (h : line.AnalyticIn D L) (hc : IsPreconnected D) (ha : a ∈ D)
    (hf : ∃ᶠ z in 𝓝[≠] a, z ∈ L) : D ⊆ L := by
  refine Set.Subset.trans (hc.subset_of_closure_inter_subset isOpen_interior
    ⟨a,ha,interior_of_accumulation h ha hf⟩ ?_) interior_subset
  rintro x ⟨hx,hd⟩
  by_contra hn
  have hi : x ∈ closure (L \ {x}) := closure_mono (show interior L ⊆ L \ {x} from fun z (hz : z ∈ interior L) ↦
    ⟨interior_subset hz,fun he ↦ hn ((show z = x from he) ▸ hz)⟩) hx
  exact hn (interior_of_accumulation h hd (mem_closure_ne_iff_frequently_within.mp hi))

theorem no_accumulation (h : line.AnalyticIn D L) (hc : IsPreconnected D) (ht : ¬ D ⊆ L)
    (ha : a ∈ D) : ∀ᶠ z in 𝓝[≠] a, z ∉ L :=
  not_frequently.mp (fun hf ↦ ht (propagation h hc ha hf))

end PlaneAnalytic

end Atlas

end ANNS.ChapterIII.ComplexGeometry
