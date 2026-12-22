module

public import ANNS.ChapterIII.LocalBlowDouble
public import ANNS.ChapterIII.TowerAnalyticComponents
public import ANNS.ChapterIII.TowerSeparateOpen

/-! # ANNS III.2.71–72. Smoothing with ordinary double crossings off compact exceptional components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
open IdentityGluing.Neighbourhoods

/-- A partition into relatively open compact pieces suffices. The pieces
may be arbitrarily numerous before passing to a countable subcover. -/
theorem Split.of_partition (h : IsComplexSpace R) (w : IsClosed W) (C : ι → Set R.space)
    (hc : ∀ i, IsCompact (C i)) (sub : ∀ i, C i ⊆ W) (cl : ∀ i, IsClosed (W \ C i))
    (sep : Pairwise (fun i j => Disjoint (C i) (C j)))
    (cov : ∀ x ∈ W, ∃ i, x ∈ C i) : Split R W := by
  have := h.hausdorff
  have := h.countable
  have := remark_2_30 h
  let U (i : ι) : Opens R.space := ⟨(W \ C i)ᶜ,(cl i).isOpen_compl⟩
  have inside (i : ι) : C i ⊆ U i := fun _ a b => b.2 a
  have trace (i : ι) : W ∩ (U i : Set R.space) ⊆ C i :=
    fun _ a => Classical.byContradiction fun b => a.2 ⟨a.1,b⟩
  obtain ⟨s,hs,hcov⟩ := w.isLindelof.elim_countable_subcover
    (fun i => (U i : Set R.space)) (fun i => (U i).isOpen) (by
      intro x hx
      obtain ⟨i,hi⟩ := cov x hx
      exact mem_iUnion.mpr ⟨i,inside i hi⟩)
  have count : Countable s := countable_coe_iff.mpr hs
  have avoid (i j : s) (e : i ≠ j) : Disjoint (C i) (U j : Set R.space) := by
    exact disjoint_left.mpr fun _ a b => disjoint_left.mp
      (sep (Subtype.val_injective.ne e)) a (trace j ⟨sub i a,b⟩)
  obtain ⟨V,v,l,d⟩ := disjoint_open (fun i : s => C i) (fun i => U i)
    (fun i => (hc i).isClosed) (fun i => inside i) avoid
  refine ⟨s,count,⟨fun i => R.restrict (V i),fun i => inclusion R (V i)⟩,
    fun _ => inferInstance,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨⟨i,hi⟩,⟨x,v ⟨i,hi⟩ (trace i ⟨hx,hu⟩)⟩,rfl⟩
  · intro i j x y e
    by_contra ne
    have a : (inclusion R (V i)).val.base x ∈ V i := x.property
    rw [show (inclusion R (V i)).val.base x = (inclusion R (V j)).val.base y from e] at a
    exact disjoint_left.mp (d ne) a y.property
  · intro i
    let f := inclusion R (V i)
    have e : f.val.base ⁻¹' W = f.val.base ⁻¹' C i := by
      ext x
      exact ⟨fun a => trace i ⟨a,l i x.property⟩,fun a => sub i a⟩
    change IsCompact (f.val.base ⁻¹' W)
    rw [e]
    exact compact_preimage_open f (fun x hx => ⟨⟨x,v i hx⟩,rfl⟩) (hc i)

/-- Compact connected components of an analytic exceptional set suffice. -/
theorem Split.of_components (h : IsComplexSpace R) (w : AnalyticSubset R W)
    (hc : ∀ x ∈ W, IsCompact (connectedComponentIn W x)) : Split R W := by
  let I := {C : Set R.space // ∃ x ∈ W, C = connectedComponentIn W x}
  refine Split.of_partition h (analytic_closed w) (fun i : I => i.val) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨_,x,hx,rfl⟩
    exact hc x hx
  · rintro ⟨_,x,_,rfl⟩
    exact connectedComponentIn_subset W x
  · rintro ⟨_,x,_,rfl⟩
    exact closed_except_component h w x
  · intro i j ne
    refine disjoint_left.mpr fun z a b => ne (Subtype.ext ?_)
    obtain ⟨x,_,ex⟩ := i.property
    obtain ⟨y,_,ey⟩ := j.property
    rw [ex] at a
    rw [ey] at b
    rw [ex,ey,connectedComponentIn_eq a,connectedComponentIn_eq b]
  · intro x hx
    exact ⟨⟨_,x,hx,rfl⟩,mem_connectedComponentIn hx⟩

theorem DoubleOutside.compact_components (a : DoubleOutside R W) (h : IsComplexSpace R)
    (hr : Reduced R) (w : AnalyticSubset R W) (c : W ⊆ singular R)
    (hc : ∀ x ∈ W, IsCompact (connectedComponentIn W x)) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ R), Smoothing f :=
  a.smoothing h hr w c (Split.of_components h w hc)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
