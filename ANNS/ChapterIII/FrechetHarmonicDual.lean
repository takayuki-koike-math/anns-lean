module

public import ANNS.ChapterIII.FrechetHarmonicClass
public import ANNS.ChapterIII.FrechetHodgeClosedRange

/-! # ANNS III.2.120. Every functional on cohomology is represented by a harmonic form -/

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

theorem box_symm (u v : F C q) :
    ⟪j C q (box C q u), j C q v⟫_ℂ = ⟪j C q u, j C q (box C q v)⟫_ℂ := by
  rw [energy,← inner_conj_symm (𝕜 := ℂ) (j C q u) (j C q (box C q v)),energy,
    map_add,inner_conj_symm,inner_conj_symm]

theorem cycle_box (h : Regular C) (t : F C q) :
    toCohomology C q h (box C q t) = 0 :=
  (quotient_zero_iff C q _).mpr ⟨down C q t,(projected_box_eq C q h t).symm⟩

theorem dual_harmonic (h : Regular C) (hf : FiniteCohomology C)
    (L : Coho C q →ₗ[ℂ] ℂ) :
    ∃ u : Harmonic C q,∀ t : Z C q,
      L (quotient C.d C.dSq q t) = ⟪j C q u.val,j C q t.val⟫_ℂ := by
  have := hf q
  have := t2 C q hf
  let M : Coho C q →L[ℂ] ℂ := ⟨L,L.continuous_of_finiteDimensional⟩
  let N := M.comp (toCohomology C q h)
  have hz (t : F C q) : N (box C q t) = 0 := by
    rw [show N _ = M (toCohomology C q h (box C q t)) from rfl,cycle_box,map_zero]
  obtain ⟨u,hu⟩ := h q N 0 (fun t ↦ by rw [hz,map_zero,inner_zero_left])
  have hm : u ∈ Harmonic C q := by
    apply (show Injective (j C q) from (C.stage q).injective)
    rw [map_zero]
    apply test_ext C q
    intro t
    rw [box_symm,← hu,hz,inner_zero_left]
  refine ⟨⟨u,hm⟩,fun t ↦ ?_⟩
  exact (congrArg M (toCohomology_cycle C q h t).symm).trans (hu t.val)

end ANNS.ChapterIII.FrechetHodge
