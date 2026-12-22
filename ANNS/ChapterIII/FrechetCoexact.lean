module

public import ANNS.ChapterIII.FrechetHodgeClosedRange

/-! # ANNS III.2.120. Smooth forms orthogonal to all smooth cycles lie in the actual adjoint range -/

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

theorem coexact (h : Regular C) (hf : FiniteCohomology C)
    (v : F C q) (hv : ∀ u,C.d q u = 0 → ⟪j C q v,j C q u⟫_ℂ = 0) :
    ∃ w,C.b q w = v := by
  obtain ⟨M,hM⟩ := transpose C q hf (pair C q (j C q v)) hv
  let L := M.comp (projection C (q+1) h)
  have hd (u : F C q) :
      L (C.d q u) = ⟪j C q v,j C q u⟫_ℂ := by
    change M (smoothProjection C (q+1) h (C.d q u)) = _
    rw [projection_fixed C (q+1) h (u := C.d q u) (square C.d C.dSq q u)]
    exact hM u
  have he (t : F C (q+1)) :
      L (box C (q+1) t) = ⟪j C (q+1) (C.d q v),j C (q+1) t⟫_ℂ := by
    change M (smoothProjection C (q+1) h (box C (q+1) t)) = _
    rw [projected_box_eq,C.adjoint]
    exact hM (C.b q t)
  obtain ⟨w,hw⟩ := h (q+1) L (C.d q v) he
  refine ⟨w,(C.stage q).injective (test_ext C q ?_)⟩
  intro t
  rw [adjoint']
  exact (hw _).symm.trans (hd t)

theorem split_closed (h : Regular C) (hf : FiniteCohomology C) (v : F C q) :
    ∃ w, v = smoothProjection C q h v + C.b q w := by
  obtain ⟨w,hw⟩ := coexact C q h hf (v - smoothProjection C q h v) (by
    intro u hu
    rw [map_sub,inner_sub_left,projection_inner C q h v hu,sub_self])
  exact ⟨w,by rw [hw,add_sub_cancel]⟩

end ANNS.ChapterIII.FrechetHodge
