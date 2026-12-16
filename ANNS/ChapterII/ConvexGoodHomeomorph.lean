module

public import ANNS.ChapterII.ConvexGoodRefinements

/-! # II.3.81. Transport of good covers and their cofinality by homeomorphisms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u v

variable {X Y : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

def pullOpen (e : X ≃ₜ Y) (D : Opens Y) : Opens X :=
  ⟨e ⁻¹' (D : Set Y),D.isOpen.preimage e.continuous⟩

theorem pullOpen_total (e : X ≃ₜ Y) {V : ι → Opens Y} (hv : iSup V = ⊤) :
    iSup (pullOpen e ∘ V) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show e x ∈ iSup V from hv.ge trivial)
  exact Opens.mem_iSup.mpr ⟨i,hi⟩

theorem Good.homeomorph (e : X ≃ₜ Y) {V : ι → Opens Y} (h : Good V) :
    Good (pullOpen e ∘ V) := by
  intro m t ht
  have eq : e '' (⋂ i, sets (pullOpen e ∘ V) (t i)) = ⋂ i, sets V (t i) := by
    change e '' (⋂ i, e ⁻¹' sets V (t i)) = _
    rw [← Set.preimage_iInter,Set.image_preimage_eq _ e.surjective]
  have hg : ContractibleSpace (e '' (⋂ i, sets (pullOpen e ∘ V) (t i))) := by
    have hx := ht.image e
    rw [eq] at hx ⊢
    exact h m t hx
  exact (e.isEmbedding.homeomorphImage _).contractibleSpace

theorem GoodRefinements.of_homeomorph (e : X ≃ₜ Y) (h : GoodRefinements Y) :
    GoodRefinements X := by
  intro D
  let B := pullOpen e.symm ∘ D.family
  have hb : iSup B = ⊤ := pullOpen_total e.symm D.total
  obtain ⟨κ,V,hv,hg,⟨r⟩⟩ := h (Cover.ofFamily B hb)
  let s := (Cover.fromFamily hb).comp r
  refine ⟨κ,pullOpen e ∘ V,pullOpen_total e hv,hg.homeomorph e,⟨⟨s.index,?_⟩⟩⟩
  intro j x hx
  have he : e.symm (e x) ∈ D.family (s.index j) := s.le j hx
  rwa [e.symm_apply_apply] at he

theorem GoodRefinements.homeomorph_iff (e : X ≃ₜ Y) :
    GoodRefinements X ↔ GoodRefinements Y :=
  ⟨of_homeomorph e.symm,of_homeomorph e⟩

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem goodRefinements_of_chart {A : Set E} (ha : IsOpen A) (e : X ≃ₜ A) :
    GoodRefinements X :=
  goodRefinements_of_openEmbedding (ha.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)

theorem goodRefinements_of_open_subset {f : X → E} (hf : Topology.IsOpenEmbedding f)
    (V : Opens X) : GoodRefinements (TopCat.of (V : Set X)) :=
  goodRefinements_of_openEmbedding (X := TopCat.of (V : Set X))
    (hf.comp V.isOpen.isOpenEmbedding_subtypeVal)

end ANNS.ChapterII.OrderedCech.TopologicalComparison
