module

public import Oka.AnalyticSpaceRepresentTopology

/-! Over a Hausdorff second countable base the point space of a locally representable family is Hausdorff, locally compact and second countable. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Problem
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}

namespace Cover
variable (c : Cover F)
include c

theorem at_point (p : Points F) : p ∈ range (c.chart (projection p)).base :=
  ((c.chart _).range_iff p).mpr (c.covers _)

theorem hausdorff : T2Space (Points F) := by
  constructor
  intro p q h
  by_cases e : projection p = projection q
  · obtain ⟨C,hp,hq⟩ : ∃ C : Chart F, p ∈ range C.base ∧ q ∈ range C.base :=
      ⟨_,c.at_point p,e.symm ▸ c.at_point q⟩
    obtain ⟨x,rfl⟩ := hp
    obtain ⟨y,rfl⟩ := hq
    obtain ⟨U,V,a,b,u,v,d⟩ := t2_separation (show x ≠ y from fun k => h (congrArg C.base k))
    exact ⟨_,_,C.open_map _ a,C.open_map _ b,mem_image_of_mem _ u,mem_image_of_mem _ v,
      disjoint_image_of_injective C.embedding.injective d⟩
  obtain ⟨U,V,a,b,u,v,d⟩ := t2_separation e
  exact ⟨_,_,a.preimage (continuous_projection F),b.preimage (continuous_projection F),
    u,v,d.preimage _⟩

theorem compact_neighbourhoods : LocallyCompactSpace (Points F) := by
  have := c.hausdorff
  have : WeaklyLocallyCompactSpace (Points F) := by
    constructor
    intro p
    obtain ⟨C,x,rfl⟩ : ∃ (C : Chart F) (x : C.source), C.base x = p :=
      ⟨_,c.at_point p⟩
    obtain ⟨K,k,m⟩ := exists_compact_mem_nhds x
    exact ⟨_,k.image C.base.hom.continuous,C.open_map.image_mem_nhds m⟩
  infer_instance

theorem countable : SecondCountableTopology (Points F) := by
  obtain ⟨s,hs,e⟩ := isOpen_iUnion_countable (fun y => ((c.chart y).domain : Set Y))
    (fun y => (c.chart y).domain.isOpen)
  let _ := hs.to_subtype
  let D (i : s) := range (c.chart i.val).base
  have : ∀ i, SecondCountableTopology (D i) :=
    fun i => (c.chart i.val).embedding.isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := D)
    (fun i => (c.chart i.val).embedding.isOpen_range) (eq_univ_of_forall fun p => ?_)
  have t : projection p ∈ ⋃ y ∈ s, ((c.chart y).domain : Set Y) := by
    rw [e]
    exact mem_iUnion.mpr ⟨_,c.covers _⟩
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp t
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,((c.chart _).range_iff p).mpr h⟩
end Cover
end Problem
end Oka.Grauert.AnalyticSpace
