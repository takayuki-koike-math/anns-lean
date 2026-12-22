module

public import ANNS.ChapterIII.PrismTriangulation
public import ANNS.ChapterIII.SharedSimplices

/-! # Pulling back subcomplexes along product projections -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.Prism

variable {J : Type} {ι : J → Type} [∀ j, LinearOrder (ι j)]
    {s t : Finset (∀ j, ι j)} {w z : (∀ j, ι j) → ℝ}

open CWBridge

variable {X : J → Type} [∀ j, TopologicalSpace (X j)] {T : ∀ j, Triangulation (X j) (ι j)}


variable {U : Triangulation (∀ j, X j) (∀ j, ι j)} {x y : ∀ j, X j}

theorem Fits.projected_face (h : Fits T U) (hx : Carried (U.homeomorph x).val s) (j : J) :
    Carried ((T j).homeomorph (x j)).val (projected s j) := by
  rw [(h x s hx).2 j]
  exact marginal_carried hx j

theorem Fits.projected_shared (h : Fits T U) (he : Shared U x y) (j : J) :
    Shared (T j) (x j) (y j) := by
  obtain ⟨s,hx,hy⟩ := he
  exact ⟨_,h.projected_face hx j,h.projected_face hy j⟩

theorem Fits.coordinate (h : Fits T U) (j : J) {B : Set (X j)} (hb : OnFaces (T j) B) :
    OnFaces U {x | x j ∈ B} :=
  ⟨hb.closed.preimage (continuous_apply j),fun he => hb.shared (h.projected_shared he j)⟩

theorem Fits.rectangle (h : Fits T U) {B : ∀ j, Set (X j)} (hb : ∀ j, OnFaces (T j) (B j)) :
    OnFaces U {x | ∀ j, x j ∈ B j} := by
  have e : {x : ∀ j, X j | ∀ j, x j ∈ B j} = ⋂ j, {x | x j ∈ B j} :=
    by ext; simp
  rw [e]
  exact OnFaces.iInter fun j => h.coordinate j (hb j)

end ANNS.ChapterIII.Triangulations.Prism

namespace ANNS.ChapterIII.Triangulations

theorem finite_product {J : Type} [Finite J] [Nonempty J] {X : J → Type}
    [∀ j, TopologicalSpace (X j)] [∀ j, T2Space (X j)]
    (h : ∀ j, Triangulable (X j)) : Triangulable (∀ j, X j) := by
  choose ι hι using h
  let T (j : J) := (hι j).some
  let := Fintype.ofFinite J
  let _ : ∀ j, LinearOrder (ι j) := fun _ => IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨U,_⟩ := Prism.triangulation T
  exact ⟨_,⟨U⟩⟩

end ANNS.ChapterIII.Triangulations
