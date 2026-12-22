module

public import ANNS.ChapterIII.TowerSeparateUnion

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

/-- Give each point to the first chart containing it, then shrink. -/
theorem countable_charts {ι : Type} [Countable ι] (h : IsComplexSpace R) (hr : Reduced R)
    (U : ι → Opens R.space)
    (closed : ∀ i, IsClosed (singular R ∩ (U i : Set R.space)))
    (cover : ∀ x ∈ singular R, ∃ i, x ∈ U i)
    (a : ∀ i, Parallel.Resolvable (R.restrict (U i))) :
    Parallel.Resolved R := by
  let := Encodable.ofCountable ι
  let n : ι → ℕ := Encodable.encode
  have hinj : Function.Injective n := Encodable.encode_injective
  let G (i : ι) := singular R ∩ (U i : Set R.space)
  let D (i : ι) := ⋃ j ∈ {j | n j < n i}, G j
  let E (i : ι) := ⋃ j ∈ {j | n j < n i}, (U j : Set R.space)
  have hD (i : ι) : IsClosed (D i) := by
    have hf : {j | n j < n i}.Finite := (finite_lt_nat _).preimage hinj.injOn
    exact hf.isClosed_biUnion fun j _ => closed j
  let V (i : ι) : Opens R.space := ⟨(U i : Set R.space) \ D i,(U i).isOpen.sdiff (hD i)⟩
  let F (i : ι) := G i \ E i
  refine closed_parts h hr F V ?_ ?_ ?_ ?_ ?_
  · exact fun i => (closed i).sdiff (isOpen_iUnion fun j =>
      isOpen_iUnion fun _ => (U j).isOpen)
  · intro i x hx
    refine ⟨hx.1.2,fun hd => hx.2 ?_⟩
    obtain ⟨j,hj,a⟩ := mem_iUnion₂.mp hd
    exact mem_biUnion hj a.2
  · intro i j hne
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases lt_or_gt_of_ne (hinj.ne hne) with lt|gt
    · exact hy.2 (mem_biUnion lt hx.1)
    · exact hx.2 (mem_biUnion gt hy.1)
  · intro x hx
    have hex : ∃ k, ∃ i, n i = k ∧ x ∈ U i := by
      obtain ⟨i,hi⟩ := cover x hx
      exact ⟨_,i,rfl,hi⟩
    obtain ⟨i,e,hi⟩ := Nat.find_spec hex
    refine ⟨i,⟨hx,hi⟩,?_⟩
    intro he
    obtain ⟨j,hj,b⟩ := mem_iUnion₂.mp he
    exact not_lt_of_ge (e.le.trans (Nat.find_min' hex ⟨j,rfl,b⟩)) hj
  · intro i
    obtain ⟨j,hj,_⟩ := sub_open (R.inclusion (V i)) (R.inclusion (U i)) (by
      rw [OpenLift.incl_range,OpenLift.incl_range]
      exact sdiff_subset)
    exact (a i).pull j

/-- It suffices to resolve open charts with relatively closed trace on the
singular set. Second countability supplies the countable subcover. -/
theorem clopen_charts (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, ∃ U : Opens R.space, x ∈ U ∧
      IsClosed (singular R ∩ (U : Set R.space)) ∧ Parallel.Resolvable (R.restrict U)) :
    Parallel.Resolved R := by
  have := h.countable
  choose U hx hc b using fun x : singular R => g x x.property
  obtain ⟨s,hs,hcov⟩ := (singular_closed R).isLindelof.elim_countable_subcover
    (fun i => (U i : Set R.space)) (fun i => (U i).isOpen)
    (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩)
  have : Countable s := countable_coe_iff.mpr hs
  refine countable_charts h hr (fun i : s => U i) (fun i => hc i) ?_ (fun i => b i)
  intro x hx'
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hcov hx')
  exact ⟨⟨i,hi⟩,hu⟩

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
