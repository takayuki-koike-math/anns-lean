module

import ANNS.ChapterI.GeometricCubeCohomology

/-! I.8.52 with geometric integer degrees, including the dimension-zero and
negative-degree endpoints and a non-scalar finite coefficient space. -/

noncomputable section
open ANNS ANNS.EuclideanCurrents ANNS.CompactCube

example : GeometricCohomology (F := Fin 4 → ℂ) (standardDomain 3) 3 0 ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  geometricCubeFiniteRankEquiv 3 4

example : Subsingleton (GeometricCohomology (F := ℂ) (standardDomain 3) 3 2) :=
  geometricCube_off_zero 3 2 (by decide)

example : Subsingleton (GeometricCohomology (F := ℂ) (standardDomain 2) 2 (-1)) :=
  geometricCube_off_zero 2 (-1) (by decide)

example : GeometricCohomology (F := Fin 2 → ℂ) (standardDomain 0) 0 0 ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  geometricCubeFiniteRankEquiv 0 2
