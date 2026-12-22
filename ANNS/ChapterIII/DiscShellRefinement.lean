module

public import ANNS.ChapterIII.DiscShellPieces

/-! # Refining each shell piece using finitely many visible boundary arcs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology ANNS.SimplicialStars ANNS.Riemann
open scoped Classical Manifold ContDiff
namespace ANNS.ChapterIII.Triangulations.OpenCurve

variable {X : Type} [TopologicalSpace X] [T2Space X]

theorem refine_from_drawing {O : Set X} (ho : IsOpen O) (hc : IsCompact (closure O))
    (e : OpenPartialHomeomorph X (ℝ × ℝ)) (hs : closure O ⊆ e.source)
    {A : Set (ℝ × ℝ)} (d : Drawing A) (hd : e '' frontier O ⊆ A) :
    ∃ B, DiscRefinement O B := by
  have hop := e.isOpen_image_of_subset_source ho (subset_closure.trans hs)
  have hcp := hc.image_of_continuousOn (e.continuousOn.mono hs)
  have hsub : closure (e '' O) ⊆ e '' closure O :=
    closure_minimal (image_mono subset_closure) hcp.isClosed
  have ht : closure (e '' O) ⊆ e.target := hsub.trans (image_subset_iff.mpr
    (fun _ hx => e.map_source (hs hx)))
  have hf : frontier (e '' O) ⊆ A := by
    rw [hop.frontier_eq]
    rintro z ⟨hz,hn⟩
    obtain ⟨x,hx,rfl⟩ := hsub hz
    exact hd ⟨x,⟨hx,fun h => hn ⟨_,interior_subset h,rfl⟩⟩,rfl⟩
  have h := d.disc_refinement hop (hcp.of_isClosed_subset isClosed_closure hsub) hf e ht
  have he : e.symm '' (e '' O) = O := by
    rw [image_image]
    exact image_congr (fun x hx => e.left_inv (hs (subset_closure hx))) |>.trans (image_id _)
  rw [he] at h
  exact ⟨_,h⟩

namespace Family

variable [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X] {V : X → Set X} (C : Family X V)

theorem refinement (i : C.I) : ∃ B, DiscRefinement (C.piece i) B := by
  let J := {j | C.rank j ≤ C.rank i}
  have hf : J.Finite := (C.toCover.finite_earlier (C.rank i + 1)).subset
    (fun _ h => Nat.lt_succ_of_le h)
  let := hf.to_subtype
  have bad := Set.finite_iUnion (fun j : J =>
    (C.disk j).finite_bad_directions (C.disk i) (C.pos j) (C.bound j))
  obtain ⟨k,hk⟩ := bad.exists_notMem
  let P := fun j : J => (C.disk i).plane k '' (C.rim j ∩ C.block i)
  have hex (j : J) : Nonempty (Drawing (P j)) := by
    apply (C.disk j).visible_drawing (C.disk i) (C.pos j) (C.bound j) (C.bound i)
      _ (fun h => hk (mem_iUnion.mpr ⟨j,h⟩))
    by_cases h : j.val = i
    · rw [h]
      exact Or.inr ((C.disk i).circle_subset_closedDisc _)
    exact Or.inl (C.pair _ _ h)
  have hpair (j l : J) (hne : j ≠ l) : (P j ∩ P l).Finite := by
    apply ((C.pair _ _ (mt Subtype.ext hne)).image ((C.disk i).plane k)).subset
    rintro z ⟨⟨x,⟨hx,hx'⟩,rfl⟩,⟨y,⟨hy,hy'⟩,he⟩⟩
    have hin := (C.disk i).closedDisc_subset_source (C.bound i)
    have e := (C.disk i).plane_inj k (hin hy') (hin hx') he
    subst y
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  let e := (C.disk i).chart.transHomeomorph (shear k)
  refine refine_from_drawing (C.open_piece i) (C.compact_piece i) e
    ((C.panel_sub i).trans ((C.disk i).closedDisc_subset_source (C.bound i)))
    (Drawing.combine (fun j => (hex j).some) hpair) ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (C.frontier_sub i hx)
  exact mem_iUnion.mpr ⟨⟨j,hj⟩,x,⟨h,C.panel_sub i (frontier_subset_closure hx)⟩,rfl⟩

end Family
end ANNS.ChapterIII.Triangulations.OpenCurve
