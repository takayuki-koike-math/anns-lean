module

public import ANNSUeda.Suspension.Lattice

/-! # ANNS IV.7. The exact kernel and a fundamental strip. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

theorem period_iff : S.base z = 0 ↔ ∃ m n : ℤ,z = (m:ℂ) + n * S.τ := by
  constructor
  · intro hz
    have step (i : Fin 2) : ∃ m : ℤ,S.periods z i = (m:ℝ) := by
      have h : ((S.periods z i : ℝ) : AddCircle (1:ℝ)) = 0 := congrFun hz i
      rw [AddCircle.coe_eq_zero_iff] at h
      obtain ⟨m,hm⟩ := h
      exact ⟨m,by simpa using hm.symm⟩
    obtain ⟨m,hm⟩ := step 0
    obtain ⟨n,hn⟩ := step 1
    exact ⟨m,n,by simpa [value,hm,hn] using
      (show z = value S.τ (S.periods z) from (S.periods.symm_apply_apply z).symm)⟩
  rintro ⟨m,n,rfl⟩
  exact S.period _ _

theorem fundamental (x : Torus) :
    ∃ z : ℂ,S.base z = x ∧ 0 ≤ z.im ∧ z.im < S.τ.im := by
  obtain ⟨y,rfl⟩ := S.lattice.surjective x
  let n : ℤ := ⌊y.im/S.τ.im⌋
  have h₁ : (n:ℝ) * S.τ.im ≤ y.im := (le_div_iff₀ S.upper).mp (Int.floor_le _)
  have h₂ : y.im < ((n:ℝ)+1) * S.τ.im := (div_lt_iff₀ S.upper).mp (Int.lt_floor_add_one _)
  have ht : S.base (n * S.τ) = 0 := by simpa using S.period 0 n
  refine ⟨y - n * S.τ,?_,?_⟩
  · rw [map_sub,ht,sub_zero]
  · simp only [Complex.sub_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,
      add_zero]
    constructor <;> linarith

end Data

end
end ANNS.ChapterIV.Suspension
