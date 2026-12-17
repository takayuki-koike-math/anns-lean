module

public import ANNS.ChapterIII.RankJumpSections
public import ANNS.ChapterII.SheafModuleCriteria

/-! # ANNS III.2.13. Cancellation and divisibility on every open set, including the origin -/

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

set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true
open Modules Descent Descent.Frame Twist.LocalCoordinates TensorStalk

variable {U : Opens ℂ} {z : ℂ}

theorem injective (U : Opens ℂ) : Injective (φ.val.app (Opposite.op U)) := by
  intro a b hab
  apply coeff_inj
  apply Subtype.ext
  funext y
  have h (z : ℂ) (hz : z ∈ U) (hne : z ≠ 0) :
      (coeff a).val ⟨z,hz⟩ = (coeff b).val ⟨z,hz⟩ := by
    apply mul_left_cancel₀ hne
    exact (apply a ⟨z,hz⟩).symm.trans ((congrArg
      (fun s : sec L.sheaf U ↦ (coeff s).val ⟨z,hz⟩) hab).trans (apply b ⟨z,hz⟩))
  by_cases hy : y.val = 0
  · rw [← Atlas.extend_eq,← Atlas.extend_eq]
    apply tendsto_nhds_unique_of_eventuallyEq
      ((analytic a y.property).continuousAt.mono_left (nhdsWithin_le_nhds (s := {y.val}ᶜ)))
      ((analytic b y.property).continuousAt.mono_left nhdsWithin_le_nhds)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds y.property),
      self_mem_nhdsWithin] with z hz hne
    exact (Atlas.extend_eq (coeff a) ⟨z,hz⟩).trans ((h z hz (hy ▸ (show z ≠ y.val from hne))).trans
      (Atlas.extend_eq (coeff b) ⟨z,hz⟩).symm)
  · exact h y.val y.property hy

instance mono : Mono φ :=
  (SheafModules.mono_iff_sections_injective _ φ).mpr injective

def divide (a : sec L.sheaf U) : sec L.sheaf U :=
  sect (ofGood Atlas.line U (dslope (Atlas.extend (coeff a)) 0)
    fun _ hz ↦ line_good.mpr ((analytic a hz).dslope 0))

theorem divide_apply (a : sec L.sheaf U) (y : U) :
    (coeff (φ.val.app (Opposite.op U) (divide a))).val y =
      (coeff a).val y - Atlas.extend (coeff a) 0 := by
  rw [apply,divide,coeff_sect]
  change y.val * dslope (Atlas.extend (coeff a)) 0 y.val = _
  simpa only [sub_zero,smul_eq_mul,Atlas.extend_eq] using
    sub_smul_dslope (Atlas.extend (coeff a)) (0 : ℂ) y.val

theorem divisible_iff (a : sec L.sheaf U) :
    (∃ b, φ.val.app (Opposite.op U) b = a) ↔ ∀ h : (0 : ℂ) ∈ U, (coeff a).val ⟨0,h⟩ = 0 := by
  constructor
  · rintro ⟨b,rfl⟩ h
    rw [apply,zero_mul]
  · intro h
    have he : Atlas.extend (coeff a) 0 = 0 := by
      unfold Atlas.extend
      split
      · exact h _
      · rfl
    refine ⟨divide a,coeff_inj (Subtype.ext ?_)⟩
    funext y
    rw [divide_apply,he,sub_zero]

end RankJump

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
