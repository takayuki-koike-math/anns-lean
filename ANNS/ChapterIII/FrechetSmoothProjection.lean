module

public import ANNS.ChapterIII.FrechetHodgeProjection

/-! # ANNS III.2.120. Elliptic regularity turns the projection onto cycles into a smooth form -/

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

theorem orthogonal_coexact (v : Hilb C q) (t : F C (q+1)) :
    ⟪project C q v,j C q (C.b q t)⟫_ℂ = 0 :=
  Submodule.inner_right_of_mem_orthogonal ((closedCycles C q).starProjection_apply_mem _)
    (orthogonal_b C q t)

theorem projected_box (u t : F C q) :
    ⟪project C q (j C q u),j C q (box C q t)⟫_ℂ =
      ⟪j C q (prev C q (down C q u)),j C q t⟫_ℂ := by
  rw [box_eq,map_add,inner_add_right,orthogonal_coexact,add_zero,
    orthogonal_cycle C q _ (d_prev C q _),prev_adjoint,← inner_conj_symm,prev_adjoint,
    inner_conj_symm]

def pair (v : Hilb C q) := (innerSL ℂ v).comp (j C q)

theorem project_smooth (h : Regular C) (u : F C q) :
    ∃ v : F C q, j C q v = project C q (j C q u) := by
  obtain ⟨v,hv⟩ := h q (pair C q (project C q (j C q u)))
    (prev C q (down C q u)) (projected_box C q u)
  exact ⟨v,test_ext C q (fun t ↦ (hv t).symm)⟩

def smoothProjection (h : Regular C) : Module.End ℂ (F C q) where
  toFun u := (project_smooth C q h u).choose
  map_add' u v := by
    apply (show Injective (j C q) from (C.stage q).injective)
    refine (project_smooth C q h (u+v)).choose_spec.trans ?_
    rw [map_add,map_add,map_add,(project_smooth C q h u).choose_spec,
      (project_smooth C q h v).choose_spec]
  map_smul' c u := by
    apply (show Injective (j C q) from (C.stage q).injective)
    refine (project_smooth C q h (c • u)).choose_spec.trans ?_
    rw [RingHom.id_apply,map_smul,map_smul,map_smul,(project_smooth C q h u).choose_spec]

end ANNS.ChapterIII.FrechetHodge
