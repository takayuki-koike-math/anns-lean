module

public import ANNS.ChapterIII.RankJumpMaps
public import ANNS.ChapterIII.RestrictedMap

/-! # ANNS III.2.13. Failure of closure of the local rank condition under composition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

namespace RankJump

open ProductBundle

theorem a_restricted : L.Restricted E a :=
  L.restricted_of_injective E a_hol a_injective

theorem b_restricted : E.Restricted L b :=
  E.restricted_of_surjective L b_hol b_surjective

theorem a_rank (z : ℂ) : Module.finrank ℂ (LinearMap.range (a z)) = 1 := by
  rw [LinearMap.finrank_range_of_inj (a_injective z)]
  exact Module.finrank_fin_fun ℂ

theorem b_rank (z : ℂ) : Module.finrank ℂ (LinearMap.range (b z)) = 1 := by
  rw [LinearMap.range_eq_top.mpr (b_surjective z),finrank_top]
  exact Module.finrank_fin_fun ℂ

theorem mul_injective {z : ℂ} (hz : z ≠ 0) : Injective (multiply z) :=
  fun _ _ h ↦ funext fun i ↦ mul_left_cancel₀ hz (congrFun h i)

theorem mul_rank (z : ℂ) :
    Module.finrank ℂ (LinearMap.range (multiply z)) = if z = 0 then 0 else 1 := by
  by_cases h : z = 0
  · simp [multiply,h]
  · rw [ite_eq_right h,LinearMap.finrank_range_of_inj (mul_injective h)]
    exact Module.finrank_fin_fun ℂ

theorem kernel_dim (z : ℂ) :
    Module.finrank ℂ (LinearMap.ker (multiply z)) = if z = 0 then 1 else 0 := by
  have h := (multiply z).finrank_range_add_finrank_ker
  rw [mul_rank,show Module.finrank ℂ (H 1) = 1 from Module.finrank_fin_fun ℂ] at h
  split_ifs at h ⊢ <;> omega

theorem kernel_not_bundle :
    ¬ IsLocallyConstant (fun z ↦ Module.finrank ℂ (LinearMap.ker (multiply z))) := by
  intro h
  have he := h.apply_eq_of_preconnectedSpace 0 1
  simp [kernel_dim] at he

theorem not_restricted : ¬ L.Restricted L multiply := by
  intro h
  have he := h.2.apply_eq_of_preconnectedSpace 0 1
  change Module.finrank ℂ (LinearMap.range (multiply 0)) =
    Module.finrank ℂ (LinearMap.range (multiply 1)) at he
  simp [mul_rank] at he

theorem remark_2_13 :
    L.Restricted E a ∧ E.Restricted L b ∧
    L.IsMap L (fun z ↦ (b z).comp (a z)) ∧
    ¬ L.Restricted L (fun z ↦ (b z).comp (a z)) :=
  composition.symm ▸ And.intro a_restricted ⟨b_restricted,multiply_hol,not_restricted⟩

end RankJump

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
