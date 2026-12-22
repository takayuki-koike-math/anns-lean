module

public import ANNS.ChapterIII.QuotientPanels

/-! # Triangulation after identifying finitely many points

Any continuous surjection from a compact triangulable space to a Hausdorff
space preserves triangulability if only finitely many points lie in its
nontrivial fibers. Closed subsets with finite-frontier preimages still
have finite frontier.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


open Separate CWBridge QuotientPanels

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace X] {f : X → Y}

theorem finite_identification (ht : Triangulable X) (hc : Continuous f)
    (hs : Surjective f) {S : Set X} (hf : S.Finite)
    (he : ∀ x y, f x = f y → x ≠ y → x ∈ S) : Triangulable Y := by
  obtain ⟨ι,T,hm,hd⟩ := separate ht hf
  have h : Marking T f S := ⟨hm,hd,he⟩
  let := T.finite_faces
  let : ∀ s : T.complex.faces, CompactSpace (patch T s.val) := fun s => by
    let : CompactSpace ↥(closedFace s.val) := isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace _)
    exact (coords T s.property).symm.compactSpace
  let g := fun (s : T.complex.faces) (a : patch T s.val) => (panel h s a).val
  let p := fun (s : T.complex.faces) (a : patch T s.val) => f a.val
  refine ⟨Y,⟨Riemann.triangulationOfCompactPanels (D := fun s => ↥(patch T s.val))
    (imageFace h) g (fun s => continuous_subtypeVal.comp (panel h s).continuous)
    ?_ p (fun _ => hc.comp continuous_subtypeVal) ?_ ?_⟩⟩
  · intro s
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact (panel h s a).property
    intro hy
    refine ⟨(panel h s).symm ⟨y,hy⟩,?_⟩
    simp only [g,Homeomorph.apply_symm_apply]
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨s,h₁,h₂⟩ := (T.homeomorph x).property
    exact ⟨⟨s,h₁⟩,⟨x,h₂⟩,rfl⟩
  · intro s t a b
    exact ⟨push h,pull h⟩

theorem finite_frontier_of_preimage (hc : Continuous f) (hs : Surjective f)
    {Z : Set Y} (hz : IsClosed Z) (hf : (frontier (f ⁻¹' Z)).Finite) :
    (frontier Z).Finite := by
  refine (hf.image f).subset ?_
  have hclosed : IsClosed (f '' closure (f ⁻¹' Zᶜ)) := (isClosed_closure.isCompact.image hc).isClosed
  have hsub : closure Zᶜ ⊆ f '' closure (f ⁻¹' Zᶜ) := by
    apply closure_minimal _ hclosed
    intro y hy
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨x,subset_closure hy,rfl⟩
  intro y hy
  have hm := hz.frontier_subset hy
  have hb : y ∈ closure Zᶜ := by rw [closure_compl]; exact hy.2
  obtain ⟨x,hx,rfl⟩ := hsub hb
  rw [preimage_compl,closure_compl] at hx
  exact ⟨x,⟨subset_closure hm,hx⟩,rfl⟩

end ANNS.ChapterIII.Triangulations
