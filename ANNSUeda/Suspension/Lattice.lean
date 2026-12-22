module

public import ANNSUeda.Suspension.Transverse

/-! # ANNS IV.7. The marked additive elliptic curve with periods 1 and τ. -/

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

/-- The exponential coordinate turns the two annuli of (309) into
overlapping strips. Traversal in the positive τ direction returns by f. -/
structure Data where
  τ : ℂ
  upper : 0 < τ.im
  germ : Germ

namespace Data

variable (S : Data)

abbrev f := S.germ.e
abbrev μ := S.germ.multiplier

def periods : ℂ ≃ₜ Pair where
  toFun := coeff S.τ
  invFun := value S.τ
  left_inv := value_coeff S.upper
  right_inv := coeff_value S.upper
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [coeff] <;> fun_prop
  continuous_invFun := by unfold value; fun_prop

def lattice : AdditiveCovering ℂ Torus where
  projection := {
    toFun := π ∘ S.periods
    map_zero' := by
      have he : S.periods 0 = 0 := by ext i; fin_cases i <;> simp [periods,coeff]
      rw [Function.comp_apply,he,map_zero]
    map_add' z w := by
      have he : S.periods (z+w) = S.periods z + S.periods w := by
        apply S.periods.symm.injective
        rw [Homeomorph.symm_apply_apply]
        exact ((value_add S.τ (S.periods z) (S.periods w)).trans
          (congrArg₂ (· + ·) (S.periods.symm_apply_apply z) (S.periods.symm_apply_apply w))).symm
      rw [Function.comp_apply,he,map_add]
      rfl }
  local_homeomorph := cover.local_homeomorph.comp S.periods.isLocalHomeomorph
  surjective := cover.surjective.comp S.periods.surjective

abbrev base := S.lattice.projection

theorem period (m n : ℤ) : S.base ((m:ℂ) + n * S.τ) = 0 := by
  have h : value S.τ ![(m:ℝ),(n:ℝ)] = (m:ℂ) + n * S.τ := by simp [value]
  rw [← h]
  change π (coeff S.τ (value S.τ _)) = _
  rw [coeff_value S.upper,integer_period]

theorem one : S.base 1 = 0 := by simpa using S.period 1 0

theorem tau : S.base S.τ = 0 := by simpa using S.period 0 1

end Data

end
end ANNS.ChapterIV.Suspension
