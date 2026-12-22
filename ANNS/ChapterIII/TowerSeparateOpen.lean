module

public import ANNS.ChapterIII.TowerIdentityExtension

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Neighbourhoods

/-- Shrink open sets covering countably many closed pieces, keeping each
piece inside its own open set. Only finitely many earlier closures are
removed at each index. -/
theorem disjoint_open {X ι : Type} [TopologicalSpace X] [NormalSpace X]
    [Countable ι] (F : ι → Set X) (U : ι → Opens X)
    (closed : ∀ i, IsClosed (F i)) (inside : ∀ i, F i ⊆ U i)
    (avoid : ∀ i j, i ≠ j → Disjoint (F i) (U j : Set X)) :
    ∃ V : ι → Opens X, (∀ i, F i ⊆ V i) ∧ (∀ i, V i ≤ U i) ∧
      Pairwise (fun i j => Disjoint (V i : Set X) (V j : Set X)) := by
  choose v ho hF hv using fun i => normal_exists_closure_subset (closed i)
    (U i).isOpen (inside i)
  let := Encodable.ofCountable ι
  let n : ι → ℕ := Encodable.encode
  have hinj : Function.Injective n := Encodable.encode_injective
  let E (i : ι) := ⋃ j ∈ {j | n j < n i}, closure (v j)
  have hE (i : ι) : IsClosed (E i) := by
    have hf : {j | n j < n i}.Finite := (finite_lt_nat _).preimage hinj.injOn
    exact hf.isClosed_biUnion fun j _ => isClosed_closure
  let V (i : ι) : Opens X := ⟨v i \ E i,(ho i).sdiff (hE i)⟩
  have sep {i j : ι} (h : n i < n j) : Disjoint (V i : Set X) (V j : Set X) := by
    refine disjoint_left.mpr fun x hx hy => hy.2 ?_
    exact mem_biUnion h (subset_closure hx.1)
  refine ⟨V,?_,fun i => sdiff_subset.trans (subset_closure.trans (hv i)),?_⟩
  · intro i x hx
    refine ⟨hF i hx,?_⟩
    intro h
    obtain ⟨j,hj,b⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (avoid i j (fun e => (ne_of_lt hj) (congrArg n e.symm))) hx (hv j b)
  · intro i j h
    rcases lt_or_gt_of_ne (hinj.ne h) with a|a
    · exact sep a
    · exact (sep a).symm

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
