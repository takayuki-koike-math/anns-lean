module

public import ANNS.ChapterIII.OrbitPush

/-! # A simplicial quotient after barycentric subdivision -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Motion

open Nested
variable {κ : Type} {s t : Finset ι} {x y : ι → ℝ}
    {σ τ : Finset (Finset ι)} {w z : Finset ι → ℝ}


variable {G : Subgroup (Equiv.Perm ι)} {e d : Equiv.Perm ι}


open Descent

variable {Y : Type} {q : X → Y}
    {T : Triangulation X ι} {U : Triangulation X (Finset ι)}


structure Acts (T : Triangulation X ι) (q : X → Y) (G : Subgroup (Equiv.Perm ι)) : Prop where
  lifts : ∀ e ∈ G, ∀ x : X, ∃ y, move e (T.homeomorph x).val = (T.homeomorph y).val
  orbit : ∀ x y, q x = q y ↔ ∃ e ∈ G, move e (T.homeomorph x).val = (T.homeomorph y).val
  separate : ∀ s ∈ T.complex.faces, Separate G s

theorem top_face (h : Subdivides T U) {x : X} (hw : Carried (U.homeomorph x).val σ)
    (hs : s ∈ σ) (hl : ∀ t ∈ σ, t ⊆ s) : Carried (T.homeomorph x).val s := by
  rw [← (h x σ hw).2]
  exact mean_carried (h x σ hw).1 hw hs hl

theorem Acts.criterion (a : Acts T q G) (h : Subdivides T U) : Criterion U q (tag G) := by
  constructor
  · intro σ hσ
    have hn := (U.complex.isRelLowerSet_faces hσ).1
    let p : realization U.complex := ⟨_,σ,hσ,barycenter_mem σ hn⟩
    have hc : Carried (U.homeomorph (U.homeomorph.symm p)).val σ := by
      rw [Homeomorph.apply_symm_apply]
      exact ⟨barycenter_mem σ hn,fun _ ht => barycenter_pos hn ht⟩
    exact tag_inj G (h _ _ hc).1
  intro x y σ τ hw hz
  obtain ⟨hc,hx⟩ := h x σ hw
  obtain ⟨kc,hy⟩ := h y τ hz
  obtain ⟨t,ht,hl⟩ := kc.top hz.nonempty
  have hm := (top_face h hz ht hl).mem (T.homeomorph y).property
  have hd : ∀ b ∈ τ, Separate G b := fun b hb =>
    a.separate b ((T.complex.isRelLowerSet_faces hm).2 (hl b hb) (kc.ne b hb))
  rw [a.orbit,← hx,← hy]
  exact (push_fibers hc kc hw hz hd).symm

theorem Acts.align_supports (a : Acts T q G) (h : Subdivides T U)
    {x y : X} (hx : Carried (U.homeomorph x).val σ) (hy : Carried (U.homeomorph y).val τ)
    (he : σ.image (tag G) = τ.image (tag G)) :
    ∃ u, q x = q u ∧ Shared T u y := by
  have hc := (h x σ hx).1
  have kc := (h y τ hy).1
  obtain ⟨s,hs,hl⟩ := hc.top hx.nonempty
  obtain ⟨t,ht,hl'⟩ := kc.top hy.nonempty
  have hy' := top_face h hy ht hl'
  obtain ⟨e,he,heq,_⟩ := align hc kc hs ht hl hl'
    (a.separate t (hy'.mem (T.homeomorph y).property)) he
  obtain ⟨u,hu⟩ := a.lifts e he x
  have hx' := move_carried e (top_face h hx hs hl)
  change Carried _ (lift e s) at hx'
  rw [heq,hu] at hx'
  exact ⟨u,(a.orbit _ _).mpr ⟨e,he,hu⟩,_,hx',hy'⟩

variable [TopologicalSpace Y] [T2Space Y] [WeaklyLocallyCompactSpace Y]

theorem Acts.quotient [T2Space X] (a : Acts T q G) (hp : IsProperMap q) (ho : Surjective q) :
    ∃ V : Triangulation Y (Set (Finset ι)), ∀ B : Set Y, OnFaces T (q ⁻¹' B) → OnFaces V B := by
  obtain ⟨U,hU⟩ := subdivision T
  have hc := a.criterion hU
  obtain ⟨V,hV⟩ := hc.descend hp ho
  refine ⟨V,?_⟩
  intro B hB
  refine ⟨?_,?_⟩
  · rw [← image_preimage_eq B ho]
    exact hp.isClosedMap _ hB.closed
  rintro x y ⟨s,hs,ht⟩ hx
  obtain ⟨x,rfl⟩ := ho x
  obtain ⟨y,rfl⟩ := ho y
  obtain ⟨σ,_,hw⟩ := exists_face (U.homeomorph x).property
  obtain ⟨τ,_,hz⟩ := exists_face (U.homeomorph y).property
  have he := ((hc.carried hV hw).unique hs).trans (ht.unique (hc.carried hV hz))
  obtain ⟨u,hu,hs'⟩ := a.align_supports hU hw hz he
  exact hB.shared hs' (show q u ∈ B from hu ▸ hx)

end Motion
end ANNS.ChapterIII.Triangulations
