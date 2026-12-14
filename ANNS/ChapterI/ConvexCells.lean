module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # ANNS I.7.14: compact convex bodies are cells

The gauge-rescaling homeomorphism gives a single ambient homeomorphism
carrying the body, its interior, and its boundary to the corresponding
closed ball, open ball, and sphere. This includes dimension zero.
-/

@[expose] public section
noncomputable section
open Set Metric

namespace ANNS.Cells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The stronger ambient form of I.7.14; finite dimensionality is not needed. -/
theorem exists_cell_homeomorph {D : Set E} (hD : IsCompact D) (hc : Convex ℝ D)
    (hi : (interior D).Nonempty) :
    ∃ h : E ≃ₜ E, h '' D = closedBall 0 1 ∧ h '' interior D = ball 0 1 ∧
      h '' frontier D = sphere 0 1 := by
  obtain ⟨h, hI, hC, hF⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hD.isBounded
  rw [hD.isClosed.closure_eq] at hC
  exact ⟨h, hC, hI, hF⟩

/-- A closed-cell chart, with the actual subspace topology on D. -/
def closedCellChart {D : Set E} (hD : IsCompact D) (hc : Convex ℝ D)
    (hi : (interior D).Nonempty) : D ≃ₜ closedBall (0 : E) 1 :=
  ((exists_cell_homeomorph hD hc hi).choose.image D).trans
    (Homeomorph.setCongr (exists_cell_homeomorph hD hc hi).choose_spec.1)

/-- The interior is an open cell in the same normed vector space. -/
def openCellChart {D : Set E} (hD : IsCompact D) (hc : Convex ℝ D)
    (hi : (interior D).Nonempty) : interior D ≃ₜ ball (0 : E) 1 :=
  ((exists_cell_homeomorph hD hc hi).choose.image (interior D)).trans
    (Homeomorph.setCongr (exists_cell_homeomorph hD hc hi).choose_spec.2.1)

/-- The same construction identifies the boundary with the unit sphere. -/
def boundaryCellChart {D : Set E} (hD : IsCompact D) (hc : Convex ℝ D)
    (hi : (interior D).Nonempty) : frontier D ≃ₜ sphere (0 : E) 1 :=
  ((exists_cell_homeomorph hD hc hi).choose.image (frontier D)).trans
    (Homeomorph.setCongr (exists_cell_homeomorph hD hc hi).choose_spec.2.2)

/-- I.7.14 in the Euclidean R^n model used in ANNS, including n = 0. -/
theorem proposition_7_14 {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsCompact D) (hc : Convex ℝ D) (hi : (interior D).Nonempty) :
    Nonempty (D ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      Nonempty (interior D ≃ₜ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨⟨closedCellChart hD hc hi⟩, ⟨openCellChart hD hc hi⟩⟩

end ANNS.Cells
