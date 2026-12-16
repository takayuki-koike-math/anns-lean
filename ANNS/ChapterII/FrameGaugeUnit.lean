module

public import ANNS.ChapterI.FlatLinearGroup

/-! # ANNS II.3.65, II.3.73. A nonzero vector determines an element of GL₁, uniquely. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FlatLinearGroup

theorem one_coordinate (v : Fin 1 → ℂ) : v = v 0 • (1 : Fin 1 → ℂ) := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (mul_one _).symm

theorem unit_ext {g h : LinearGroup 1} (e : g • (1 : Fin 1 → ℂ) = h • (1 : Fin 1 → ℂ)) :
    g = h := by
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro v
  rw [one_coordinate v, map_smul, map_smul]
  exact congrArg (fun w : Fin 1 → ℂ ↦ v 0 • w) e

def scaleUnit (v : Fin 1 → ℂ) : LinearGroup 1 := by
  by_cases h : v = 0
  · exact 1
  have hv : v 0 ≠ 0 := fun e ↦ h ((one_coordinate v).trans (by rw [e,zero_smul]))
  exact ⟨v 0 • ContinuousLinearMap.id ℂ _,(v 0)⁻¹ • ContinuousLinearMap.id ℂ _,
    by
      ext w i
      change v 0 * ((v 0)⁻¹ * w i) = w i
      rw [← mul_assoc,mul_inv_cancel₀ hv,one_mul],
    by
      ext w i
      change (v 0)⁻¹ * (v 0 * w i) = w i
      rw [← mul_assoc,inv_mul_cancel₀ hv,one_mul]⟩

theorem scaleUnit_one (v : Fin 1 → ℂ) (hv : v ≠ 0) : scaleUnit v • (1 : Fin 1 → ℂ) = v := by
  unfold scaleUnit
  split
  · contradiction
  · exact (one_coordinate v).symm

theorem scaleUnit_smul (g : LinearGroup 1) (v : Fin 1 → ℂ) (hv : v ≠ 0) :
    scaleUnit (g • v) = g * scaleUnit v := by
  apply unit_ext
  rw [scaleUnit_one (g • v) (mt (smul_eq_zero_iff_eq g).mp hv), mul_smul, scaleUnit_one v hv]

end ANNS.ChapterII.LocalDeRham.Gauge
