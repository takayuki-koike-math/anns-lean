module

public import Oka.UniformPartition
public import Oka.GlobalZerosComponents

/-! Local connectedness follows from uniform vanishing and compact neighbourhoods. The argument does not assume local path connectedness or a prior decomposition into irreducible pieces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {M N : SheafOfModules.{0} A.R}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)

include a

theorem component_nhds {K : Set X} (k : IsCompact K) (hp : p ∈ interior K) :
    connectedComponentIn K p ∈ 𝓝 p := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp k
  rw [connectedComponentIn_eq_image (interior_subset hp)]
  obtain ⟨L,i,hl,e⟩ := same_side a (show p ∈ (⟨interior K,isOpen_interior⟩ : Opens X) from hp)
  filter_upwards [L.isOpen.mem_nhds hl] with x hx
  refine ⟨⟨x,interior_subset (i hx)⟩,?_,rfl⟩
  rw [connectedComponent_eq_iInter_isClopen,mem_iInter]
  intro S
  obtain ⟨V,W,ov,ow,hv,hw,d⟩ := normal_separation
    (k.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ S.property.1.isClosed)
    (k.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ S.property.1.isOpen.isClosed_compl)
    (Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
  have cover (y : X) (hy : y ∈ interior K) : y ∈ V ∨ y ∈ W := by
    let z : K := ⟨y,interior_subset hy⟩
    by_cases h : z ∈ S.val
    · exact Or.inl (hv ⟨z,h,rfl⟩)
    exact Or.inr (hw ⟨z,h,rfl⟩)
  have t : x ∈ V := e ⟨V,ov⟩ ⟨W,ow⟩ d (fun y hy => cover y hy)
    (hv ⟨_,S.property.2,rfl⟩) hx
  exact by_contra fun hn => disjoint_left.mp d t (hw ⟨_,hn,rfl⟩)

theorem locally_connected : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_connected_basis.mpr
  intro x
  rw [Filter.hasBasis_iff]
  intro s
  constructor
  · intro h
    obtain ⟨U,l,o,hp⟩ := mem_nhds_iff.mp h
    obtain ⟨K,k,t,i⟩ := exists_compact_subset o hp
    refine ⟨connectedComponentIn K x,⟨component_nhds a k t,isPreconnected_connectedComponentIn⟩,
      ?_⟩
    change connectedComponentIn K x ⊆ s
    rw [connectedComponentIn_eq_image (interior_subset t)]
    rintro _ ⟨y,_,rfl⟩
    exact l (i y.property)
  rintro ⟨K,⟨k,_⟩,i⟩
  exact mem_of_superset k i

theorem compact_components (H : Convexity.Convex A) :
    GlobalZeros.Principal (unthick A) ↔ ∀ x : X, IsCompact (connectedComponent x) := by
  have := locally_connected a
  exact (GlobalZeros.components_iff H a).trans
    ⟨fun h x => (h x).2,fun h x => ⟨isOpen_connectedComponent,h x⟩⟩
end Oka.Grauert.Uniformity
