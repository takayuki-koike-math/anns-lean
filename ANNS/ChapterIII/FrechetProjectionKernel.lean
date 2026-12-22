module

public import ANNS.ChapterIII.FrechetSmoothProjection

/-! # ANNS III.2.120. The smooth projection fixes cycles and kills formal coboundaries -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.FrechetHodge
open Topology Filter Set Function NonnegativeCohomology DolbeaultQuotient
open scoped InnerProductSpace Classical
set_option maxRecDepth 4096

variable (C : ComplexData) (q : ℕ)

variable (h : Regular C)

theorem smoothProjection_spec (u : F C q) :
    j C q (smoothProjection C q h u) = project C q (j C q u) :=
  (project_smooth C q h u).choose_spec

theorem projected_cycle (u : F C q) : C.d q (smoothProjection C q h u) = 0 := by
  apply (show Injective (j C (q+1)) from (C.stage (q+1)).injective)
  rw [map_zero]
  apply test_ext C (q+1)
  intro t
  rw [inner_zero_left,C.adjoint]
  exact (smoothProjection_spec C q h u).symm ▸ orthogonal_coexact C q (j C q u) t

theorem projection_fixed {u : F C q} (hu : C.d q u = 0) :
    smoothProjection C q h u = u := by
  apply (C.stage q).injective
  exact (smoothProjection_spec C q h u).trans (Submodule.starProjection_eq_self_iff.mpr
    (in_closure C q hu))

theorem projection_inner (v : F C q) {u : F C q} (hu : C.d q u = 0) :
    ⟪j C q (smoothProjection C q h v), j C q u⟫_ℂ = ⟪j C q v,j C q u⟫_ℂ := by
  rw [smoothProjection_spec,orthogonal_cycle C q _ hu]

theorem projection_b (y : F C (q+1)) : smoothProjection C q h (C.b q y) = 0 := by
  let v := smoothProjection C q h (C.b q y)
  have hv : C.d q v = 0 := projected_cycle C q h _
  apply (show Injective (j C q) from (C.stage q).injective)
  rw [map_zero,← inner_self_eq_zero (𝕜 := ℂ)]
  change ⟪j C q v,j C q v⟫_ℂ = 0
  exact (projection_inner C q h _ hv).trans
    (((closedCycles C q).mem_orthogonal' _).mp (orthogonal_b C q y) _ (in_closure C q hv))

theorem projected_box_eq (t : F C q) :
    smoothProjection C q h (box C q t) = prev C q (down C q t) := by
  rw [box_eq,map_add,projection_b,add_zero,projection_fixed C q h (d_prev C q _)]

end ANNS.ChapterIII.FrechetHodge
