module

public import ANNS.ChapterIII.OpenMarked
public import ANNS.ChapterIII.AffineArrangement

/-! # Simultaneous zero tests on the base of a family over a plane domain

Only the relative frontiers of the zero sets need to be marked. Thus a
test may vanish identically on any number of connected components.
-/

@[expose] public section

open ANNS.SimplicialStars Set Filter Topology

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

/-- The open base can be disconnected and the zero sets need not be finite. -/
theorem curve_base {J : Type} [Finite J] {U : Set ℂ} (hu : IsOpen U)
    (D : J → ℂ → ℂ) (hd : ∀ j, AnalyticOnNhd ℂ (D j) U) :
    ∃ κ : Type, ∃ T : Triangulation U κ, ∀ j, OnFaces T {x | D j x.val = 0} := by
  let _ : LocallyCompactSpace U := hu.locallyCompactSpace
  let Z (j : J) : Set U := {x | D j x.val = 0}
  have closed (j : J) : IsClosed (Z j) := by
    have h : Continuous (fun x : U => D j x.val) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hd j x.val x.property).continuousAt.comp continuous_subtypeVal.continuousAt
    exact isClosed_eq h continuous_const
  have sparse (j : J) : Sparse (frontier (Z j)) := by
    apply sparse_of_closed_discrete isClosed_frontier
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    rcases (hd j x.val x.property).eventually_eq_zero_or_eventually_ne_zero with hz | hz
    · exfalso
      apply hx.2
      rw [mem_interior_iff_mem_nhds]
      have ht : Tendsto (Subtype.val : U → ℂ) (𝓝 x) (𝓝 x.val) :=
        continuous_subtypeVal.continuousAt
      exact ht.eventually hz
    have ht : Tendsto (Subtype.val : U → ℂ) (𝓝[≠] x) (𝓝[≠] x.val) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨continuous_subtypeVal.continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact fun e => hy (Subtype.ext e)
    rw [inf_principal_eq_bot]
    filter_upwards [ht.eventually hz] with y hy
    exact fun h => hy ((closed j).frontier_subset h)
  obtain ⟨c,T,_,hT,_⟩ := (marked_of_triangulable (normed_open hu)).adapted
    closed (sparse_iUnion sparse) (V := fun _ => univ) (fun _ => univ_mem)
  let := c
  exact ⟨_,T.triangulation,fun j => OnFaces.of_subcomplex (hT j)⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
