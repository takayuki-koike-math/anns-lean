module

public import Oka.AnalyticSpaceOpenBase

/-! An immersion is a closed immersion into a suitable open subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

theorem open_ambient (f : X ⟶ Y) (k : Topology.IsEmbedding f.base) :
    ∃ U : Opens Y, ∀ y : Y, y ∈ Set.range f.base ↔ y ∈ U ∧ y ∈ closure (Set.range f.base) := by
  let S := Set.range f.base
  let U : Opens Y := ⟨{p | ∀ᶠ y in 𝓝 p, y ∈ closure S → y ∈ S},
    isOpen_setOfPred_eventually_nhds⟩
  refine ⟨U,fun y => ⟨fun h => ⟨?_,subset_closure h⟩,fun t => t.1.self_of_nhds t.2⟩⟩
  obtain ⟨x,rfl⟩ := h
  obtain ⟨K,c,hK⟩ := exists_compact_mem_nhds x
  rw [k.nhds_eq_comap] at hK
  obtain ⟨L,hl,t⟩ := mem_comap.mp hK
  have w : ∀ᶠ y in 𝓝 (f.base x), y ∈ S → y ∈ f.base '' K := by
    filter_upwards [hl] with y hy e
    obtain ⟨z,rfl⟩ := e
    exact ⟨z,t hy,rfl⟩
  change ∀ᶠ y in 𝓝 (f.base x), y ∈ closure S → y ∈ S
  filter_upwards [w.eventually_nhds] with y hy h
  have b : y ∈ f.base '' K := by
    by_contra h'
    have o := (c.image f.base.hom.continuous).isClosed.isOpen_compl.mem_nhds h'
    obtain ⟨z,⟨p,q⟩,s⟩ := mem_closure_iff_nhds.mp h _ (hy.and o)
    exact q (p s)
  obtain ⟨z,_,e⟩ := b
  exact ⟨z,e⟩

theorem closed_into_open (f : X ⟶ Y) (k : Topology.IsEmbedding f.base)
    (w : ∀ x, Function.Surjective (f.stalkMap x)) :
    ∃ (U : Opens Y) (j : X ⟶ OpenPart.space U), ClosedImmersion j ∧
      j ≫ OpenPart.inclusion U = f := by
  obtain ⟨U,h⟩ := open_ambient f k
  have t (x : X) : f.base x ∈ U := ((h _).mp (Set.mem_range_self x)).1
  let j := OpenPart.lift U f t
  let i := OpenPart.inclusion U
  have g : j ≫ i = f := OpenPart.lift_comp U f t
  have e : i.base ∘ j.base = f.base := funext (base_apply g)
  refine ⟨U,j,⟨⟨Topology.IsEmbedding.of_comp j.base.hom.continuous
    i.base.hom.continuous (e.symm ▸ k),?_⟩,?_⟩,g⟩
  · have r : Set.range j.base = i.base ⁻¹' closure (Set.range f.base) := by
      ext y
      refine ⟨?_,fun p => ?_⟩
      · rintro ⟨x,rfl⟩
        exact subset_closure ⟨x,(base_apply g x).symm⟩
      obtain ⟨x,hx⟩ := (h (i.base y)).mpr ⟨y.property,p⟩
      exact ⟨x,(OpenPart.immersion U).embedding.injective ((base_apply g x).trans hx)⟩
    rw [r]
    exact isClosed_closure.preimage i.base.hom.continuous
  have l : ∀ x, Function.Surjective ((j ≫ i).stalkMap x) := g.symm ▸ w
  intro x s
  obtain ⟨u,hu⟩ := l x s
  exact ⟨_,(comp_stalk j i x u).symm.trans hu⟩
end Oka.Grauert.AnalyticSpace
