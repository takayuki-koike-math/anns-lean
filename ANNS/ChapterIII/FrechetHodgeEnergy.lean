module

public import ANNS.ChapterIII.FrechetHodgeComplex

/-! # ANNS III.2.120. Energy and the three subspaces in all nonnegative degrees -/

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

theorem prev_adjoint (u : F C (q-1)) (v : F C q) :
    ⟪j C q (prev C q u),j C q v⟫_ℂ =
      ⟪j C (q-1) u,j C (q-1) (down C q v)⟫_ℂ := by
  cases q with
  | zero => simp [prev,down]
  | succ q => exact C.adjoint q u v

theorem d_prev (u : F C (q-1)) : C.d q (prev C q u) = 0 := by
  cases q with
  | zero => simp [prev]
  | succ q => exact square C.d C.dSq q u

theorem box_eq (v : F C q) :
    box C q v = prev C q (down C q v) + C.b q (C.d q v) := rfl

theorem adjoint' (v : F C (q+1)) (u : F C q) :
    ⟪j C q (C.b q v),j C q u⟫_ℂ =
      ⟪j C (q+1) v,j C (q+1) (C.d q u)⟫_ℂ := by
  rw [← inner_conj_symm,← C.adjoint,inner_conj_symm]

theorem energy (u v : F C q) :
    ⟪j C q (box C q u),j C q v⟫_ℂ =
      ⟪j C (q-1) (down C q u),j C (q-1) (down C q v)⟫_ℂ +
      ⟪j C (q+1) (C.d q u),j C (q+1) (C.d q v)⟫_ℂ := by
  rw [box_eq,map_add,inner_add_left,prev_adjoint,adjoint']

theorem re_inner_self (x : Hilb C q) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem is_harmonic (u : F C q) :
    u ∈ Harmonic C q ↔ C.d q u = 0 ∧ down C q u = 0 := by
  constructor
  · intro h
    have he := congrArg Complex.re (energy C q u u)
    rw [LinearMap.mem_ker.mp h,map_zero,inner_zero_left,Complex.zero_re,
      Complex.add_re,re_inner_self C (q-1),re_inner_self C (q+1)] at he
    constructor
    · apply (C.stage (q+1)).injective
      rw [map_zero,← norm_eq_zero]
      nlinarith [norm_nonneg (j C (q+1) (C.d q u))]
    · apply (C.stage (q-1)).injective
      rw [map_zero,← norm_eq_zero]
      nlinarith [norm_nonneg (j C (q-1) (down C q u))]
  rintro ⟨hu,hv⟩
  rw [Harmonic,LinearMap.mem_ker,box_eq,hu,hv,map_zero,map_zero,zero_add]

end ANNS.ChapterIII.FrechetHodge
