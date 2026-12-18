module

public import ANNS.ChapterIII.CuspVertical

/-! # ANNS III.2.64. The cusp has point order two -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace PlaneCusp

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Coordinate VanishingOrder Atlas
open scoped ENat Weierstrass

def polynomial : HolGerm (H 2) := variableAt 1 ^ 2 - variableAt 0 ^ 3

theorem vertical_polynomial : vertical polynomial = tau ^ 2 := by
  rw [polynomial,map_sub,map_pow,map_pow,vertical_y,vertical_x,zero_pow (by decide),sub_zero]

theorem pull_polynomial : pull polynomial = 0 := by
  rw [polynomial,map_sub,map_pow,map_pow,pull_y,pull_x]
  ring

theorem polynomial_ne : polynomial ≠ 0 :=
  fun he ↦ pow_ne_zero 2 tau_ne (vertical_polynomial.symm.trans
    ((congrArg vertical he).trans (map_zero vertical)))

theorem polynomial_order : pointOrder polynomial = 2 := by
  apply le_antisymm
  · have h := pointOrder_le_radial polynomial direction
    rw [← vertical_order,vertical_polynomial,germ_pow,tau_order,nsmul_one] at h
    exact h
  have h (i : Fin 2) : variableAt i ∈ IsLocalRing.maximalIdeal (HolGerm (H 2)) := by
    change ¬IsUnit (variableAt i)
    rw [isUnit_iff_value_ne_zero,not_ne_iff]
    rfl
  apply (le_pointOrder (k := 2)).mpr
  exact Ideal.sub_mem _ (Ideal.pow_mem_pow (h 1) 2)
    (Ideal.pow_le_pow_right (show 2 ≤ 3 by decide) (Ideal.pow_mem_pow (h 0) 3))

theorem no_root {a b : HolGerm ℂ} (ha : pointOrder a = 1) : b^2 ≠ a^3 := by
  intro he
  have ht := congrArg pointOrder he
  rw [germ_pow,germ_pow,ha,nsmul_one] at ht
  cases hb : pointOrder b with
  | top => simp [hb] at ht
  | coe n =>
    rw [hb,two_nsmul,← Nat.cast_add,Nat.cast_inj] at ht
    omega

end PlaneCusp

end ANNS.ChapterIII.ComplexGeometry
