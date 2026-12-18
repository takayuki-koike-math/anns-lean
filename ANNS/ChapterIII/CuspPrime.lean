module

public import ANNS.ChapterIII.CuspPoint

/-! # ANNS III.2.64. Excluding a nontrivial factorization via the missing parameter -/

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

theorem unit_coefficient {c d b : HolGerm (H 2)} (hb : ¬IsUnit b)
    (he : polynomial = (c * variableAt 0 + d * variableAt 1) * b) : IsUnit d := by
  have hv := vertical_polynomial.symm
  rw [he,map_mul,map_add,map_mul,map_mul,vertical_x,vertical_y,mul_zero,zero_add] at hv
  have ht : tau = vertical d * vertical b := by
    apply mul_left_cancel₀ tau_ne
    exact (pow_two tau).symm.trans (hv.trans (by ring))
  have ho := congrArg pointOrder ht
  rw [tau_order,germ_mul] at ho
  by_contra hd
  have hl := add_le_add (vertical_nonunit hd) (vertical_nonunit hb)
  rw [← ho] at hl
  norm_num at hl

theorem unit_of_kernel {a b : HolGerm (H 2)} (ha : ¬IsUnit a) (he : polynomial = a * b)
    (hz : pull a = 0) : IsUnit b := by
  by_contra hb
  obtain ⟨c,d,rfl⟩ := expand ha
  have hu := unit_coefficient hb he
  rw [map_add,map_mul,map_mul,pull_x,pull_y] at hz
  have ht : pull c = -(tau * pull d) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 tau_ne)
    linear_combination hz
  apply missing (-c * (↑hu.unit⁻¹ : HolGerm (H 2)))
  rw [map_mul,map_neg,ht,neg_neg,mul_assoc,← map_mul]
  rw [show d * (↑hu.unit⁻¹ : HolGerm (H 2)) = 1 from hu.unit.val_inv,map_one,mul_one]

theorem irreducible : Irreducible polynomial := by
  refine ⟨fun hu ↦ (hu.map pull).ne_zero pull_polynomial, ?_⟩
  intro a b he
  by_cases ha : IsUnit a
  · exact Or.inl ha
  by_cases hb : IsUnit b
  · exact Or.inr hb
  have hk := pull_polynomial
  rw [he,map_mul] at hk
  rcases mul_eq_zero.mp hk with h|h
  · exact Or.inr (unit_of_kernel ha he h)
  · exact Or.inl (unit_of_kernel hb (he.trans (mul_comm a b)) h)

theorem prime : Prime polynomial := by
  let := Weierstrass.theorem_1_33 (H 2)
  exact irreducible_iff_prime.mp irreducible

end PlaneCusp

end ANNS.ChapterIII.ComplexGeometry
