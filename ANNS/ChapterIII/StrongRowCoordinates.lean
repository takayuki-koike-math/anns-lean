module

public import ANNS.ChapterIII.PositiveSpanCoordinates

/-! # ANNS III.2.103. A real basis of strong constant forms on the subspace that they span -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

theorem finite_alt (n d : ℕ) : FiniteDimensional ℝ (Alt n d) := by
  let L : Alt n d →ₗ[ℝ] (RealIndex n d → ℂ) :=
    ⟨⟨atBasis,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  apply FiniteDimensional.of_injective L
  intro f g h
  have he : atBasis f = atBasis g := h
  apply ContinuousAlternatingMap.ext
  intro v
  rw [expansion f,expansion g,he]

def strongValues (p n : ℕ) : Set (Alt n (p*2)) :=
  {v | ∃ w : Alg n,StrongAt p w ∧ v = realize (p*2) w}

theorem strong_coordinates (p n : ℕ) : Nonempty (Coordinates (strongValues p n)) := by
  let _ := finite_alt n (p*2)
  exact coordinates_exist _

end ANNS.ChapterIII.Bidegree.Frame
