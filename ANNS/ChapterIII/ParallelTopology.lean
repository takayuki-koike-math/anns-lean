module

public import ANNS.ChapterIII.ParallelIndex

/-! # ANNS III.2.71–72. Clopen summands, compact subsets, and countable sums of complex spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

attribute [local instance] Family.open_enter
variable (P : Family ι R) (Q : Family ι S)

theorem Family.constant_index : IsLocallyConstant P.index := by
  intro A
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨range (P.enter (P.index x)).val.base, ?_,
    (embedding (P.enter _)).isOpen_range,(P.mem_range _ x).mpr rfl⟩
  intro y hy
  rw [mem_preimage,(P.mem_range _ y).mp hy]
  exact hx

theorem Family.clopen (i : ι) : IsClopen (range (P.enter i).val.base) := by
  refine ⟨?_, (embedding (P.enter i)).isOpen_range⟩
  constructor
  have e : (range (P.enter i).val.base)ᶜ = P.index ⁻¹' ({i}ᶜ) := by
    ext x
    simp [P.mem_range]
  rw [e]
  exact P.constant_index _

theorem Family.compact_indices {K : Set P.total.space} (h : IsCompact K) :
    (P.index '' K).Finite := by
  obtain ⟨s,hs⟩ := h.elim_finite_subcover
    (fun i => range (P.enter i).val.base) (fun i => (P.clopen i).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨P.index x,(P.mem_range _ x).mpr rfl⟩)
  apply s.finite_toSet.subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi,hey⟩ := mem_iUnion₂.mp (hs hx)
  rw [(P.mem_range _ x).mp hey]
  exact hi

theorem Family.hausdorff (h : ∀ i, IsComplexSpace (P.obj i)) :
    T2Space P.total.space := by
  constructor
  intro x y hxy
  let i := P.index x
  have hx : x ∈ range (P.enter i).val.base := (P.mem_range i x).mpr rfl
  by_cases hy : y ∈ range (P.enter i).val.base
  · let _ := (h i).hausdorff
    exact separate_in (P.enter i) hxy hx hy
  exact ⟨_,_,(P.clopen i).isOpen,(P.clopen i).isClosed.isOpen_compl,hx,hy,disjoint_compl_right⟩

theorem Family.countable [Countable ι] (h : ∀ i, IsComplexSpace (P.obj i)) :
    SecondCountableTopology P.total.space := by
  let V := fun i => range (P.enter i).val.base
  have hv (i : ι) : IsOpen (V i) := (P.clopen i).isOpen
  have ht (i : ι) : SecondCountableTopology (V i) := by
    let _ := (h i).countable
    let e : (P.obj i).space ≃ₜ V i := (embedding (P.enter i)).isEmbedding.toHomeomorph
    exact e.symm.secondCountableTopology
  apply secondCountableTopology_of_countable_cover hv
  exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨P.index x,(P.mem_range _ x).mpr rfl⟩

theorem Family.complex [Countable ι] (h : ∀ i, IsComplexSpace (P.obj i)) :
    IsComplexSpace P.total := by
  refine ⟨P.hausdorff h,P.countable h,?_⟩
  intro x
  obtain ⟨i,y,rfl⟩ := P.covered x
  exact space_in (P.enter i) (h i) y

theorem Family.reduced (h : ∀ i, Reduced (P.obj i)) : Reduced P.total := by
  intro x
  obtain ⟨i,y,rfl⟩ := P.covered x
  exact reduced_in (P.enter i) (h i) y

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
