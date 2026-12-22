import ANNS.ChapterIII.CurveProducts

/-! Product triangulations in III.2.55, including the collision locus. -/

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Triangulations
open ANNS.SimplicialStars Set Dimension

variable {J : Type} [Finite J] {R : LocRingSpC}

example {X : J → Type} [∀ j, TopologicalSpace (X j)] [∀ j, T2Space (X j)]
    (h : ∀ j, Triangulable (X j)) : Triangulable (∀ j, X j) :=
  triangulable_pi h

example {P : J → LocRingSpC}
    (h : ∀ j, IsComplexSpace (P j)) (hd : ∀ j x, localDim (P j) x ≤ 1) :
    Triangulable (∀ j, (P j).space) :=
  curve_products h hd

variable (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1)

include h hd

example : Triangulates (univ : Set (J → R.space))
    (fun _ : Fin 1 => {x : J → R.space | ¬ Function.Injective x}) :=
  curve_collision_cells J h hd

example (i j : J) {A : Set R.space} (ha : AnalyticSubset R A) :
    Triangulates (univ : Set (J → R.space))
      (fun _ : Fin 1 => {x : J → R.space | x i = x j} ∪ {x | x j ∈ A}) := by
  let := h.hausdorff
  exact curve_power_family (F := fun _ : Unit => A) h hd (fun _ => ha)
    (locallyFinite_of_finite _) CoordinateLocus.top
    (fun _ => (CoordinateLocus.diagonal i j).union (CoordinateLocus.member j () (analytic_closed ha)))
    (fun _ => subset_univ _)
