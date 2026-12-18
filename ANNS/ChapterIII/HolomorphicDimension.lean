module

public import ANNS.ChapterIII.ParameterNumber
public import ANNS.ChapterIII.SpaceDimension
public import Oka.CoordinateKernel

/-! # ANNS III.2.40. Coordinate prime chains and dimension of the ring of holomorphic germs, including dimension zero -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

open Oka.Grauert.Coordinate
open scoped Weierstrass

theorem coordinate_prime (l : List (Fin n)) : (ideal l).IsPrime :=
  kernel l ▸ RingHom.ker_isPrime (evaluate l)

theorem coordinate_strict {i : Fin n} {l : List (Fin n)} (hi : i ∉ l) :
    ideal l < ideal (i :: l) := by
  refine lt_iff_le_not_ge.mpr ⟨tail_le _ _,?_⟩
  intro he
  have ht := (mem_iff (l := l) (variableAt i)).mp (he (variable_mem List.mem_cons_self))
  rw [evaluate_variable,ite_eq_right hi] at ht
  exact variable_ne_zero i ht

theorem coordinate_height (l : List (Fin n)) (hl : l.Nodup) :
    l.length ≤ (ideal l).height := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have := coordinate_prime l
    have := coordinate_prime (i::l)
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hl
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left (ih h) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime
      (coordinate_strict hi))

theorem hol_lower (n : ℕ) : (n : Value) ≤ ringKrullDim (Oka.HolGerm (H n)) := by
  let l := List.finRange n
  have h := coordinate_height l (List.nodup_finRange n)
  rw [show l.length = n from List.length_finRange] at h
  have := coordinate_prime l
  exact le_trans (WithBot.coe_le_coe.mpr h) (Ideal.height_le_ringKrullDim_of_isPrime (I := ideal l))

theorem hol_dimension (n : ℕ) : ringKrullDim (Oka.HolGerm (H n)) = n := by
  have := Weierstrass.theorem_1_32 (H n)
  refine le_antisymm ?_ (hol_lower n)
  let L := ContinuousLinearEquiv.refl ℂ (H n)
  apply parameters_bound (Weierstrass.coordinate L)
  rw [← Weierstrass.maximal_eq_coordinates L]
  exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.radical

theorem smooth (h : ModeledAt R x n) : localDim R x = n :=
  (ringKrullDim_eq_of_ringEquiv h.germs).trans (hol_dimension n)

theorem chart_dimension (Ω : Opens (H n)) (p : Ω) : localDim (model Ω) p = n :=
  (ringKrullDim_eq_of_ringEquiv (center p)).trans (hol_dimension n)

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
