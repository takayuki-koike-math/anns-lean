module

public import ANNS.ChapterII.FaceNeighborhoodSubcomplex
public import ANNS.ChapterII.ConvexGoodContraction
public import Mathlib.Topology.Homotopy.LocallyContractible

/-! # ANNS II.3.117. Local contractibility of the realized subcomplex and all its open neighborhoods. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars OrderedCech.TopologicalComparison.Barycentric
open Set Topology Filter
open scoped Classical unitInterval
universe u v
variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} (Δ : Set (Finset ι))
    {x y : realization K} {s : Finset ι} {a b : ℝ}
variable {X : Type v} [TopologicalSpace X] {Z V : Set X}

theorem contractible_cell (x : realization K) (m : ℕ) : ContractibleSpace (cell x m) := by
  have h : (⋂ _ : Unit, cell x m).Nonempty :=
    ⟨x,Set.mem_iInter.mpr (fun _ ↦ mem_cell x m)⟩
  have hh : ContractibleSpace (⋂ _ : Unit, cell x m) :=
    intersection_contractible (fun _ : Unit ↦ x) (fun _ ↦ m) h
  have e : (⋂ _ : Unit, cell x m) = cell x m := by ext; simp
  rwa [e] at hh

theorem local_contractions (K : PreAbstractSimplicialComplex ι) :
    StronglyLocallyContractibleSpace (realization K) := by
  apply StronglyLocallyContractibleSpace.of_bases
    (p := fun _ (_ : ℕ) ↦ True) (s := cell) _ (fun x m _ ↦ contractible_cell x m)
  intro x
  refine ⟨fun W ↦ ⟨fun hw ↦ ?_,?_⟩⟩
  · obtain ⟨U,huw,ho,hx⟩ := mem_nhds_iff.mp hw
    obtain ⟨m,h⟩ := cell_basis x ho hx
    exact ⟨m,trivial,h.trans huw⟩
  · rintro ⟨m,_,h⟩
    exact mem_of_superset ((isOpen_cell x m).mem_nhds (mem_cell x m)) h

variable (T : Triangulation X ι)

include T in
theorem locally_contractible : StronglyLocallyContractibleSpace X :=
  let := local_contractions T.complex
  T.homeomorph.isOpenEmbedding.stronglyLocallyContractibleSpace

include T in
theorem open_lc (N : Opens X) : StronglyLocallyContractibleSpace N :=
  let := locally_contractible T
  N.isOpen.stronglyLocallyContractibleSpace

theorem subcomplex_lc (h : IsSubcomplex T Z) : StronglyLocallyContractibleSpace Z := by
  obtain ⟨L,hle,he⟩ := h
  let := local_contractions L
  let f : Z → realization L := fun z ↦ ⟨(T.homeomorph z.val).val,(he z.val).mp z.property⟩
  have hf : Continuous f :=
    (continuous_subtypeVal.comp (T.homeomorph.continuous.comp continuous_subtypeVal)).subtype_mk _
  have hi' := IsEmbedding.subtypeVal.comp
    (T.homeomorph.isEmbedding.comp (IsEmbedding.subtypeVal (p := fun x ↦ x ∈ Z)))
  have hi : IsEmbedding f := IsEmbedding.of_comp hf continuous_subtypeVal hi'
  have hs : Function.Surjective f := by
    intro y
    have h : y.val ∈ realization T.complex := by
      obtain ⟨t,ht,hy⟩ := y.property
      exact ⟨t,hle ht,hy⟩
    let x := T.homeomorph.symm ⟨y.val,h⟩
    have hx : T.homeomorph x = ⟨y.val,h⟩ := T.homeomorph.apply_symm_apply _
    refine ⟨⟨x,(he x).mpr (by rw [hx]; exact y.property)⟩,Subtype.ext ?_⟩
    exact congrArg (fun z : realization T.complex ↦ z.val) hx
  exact (show IsOpenEmbedding f from ⟨hi,by rw [hs.range_eq]; exact isOpen_univ⟩
    ).stronglyLocallyContractibleSpace

end ANNS.ChapterII.FaceNeighborhood
