import ANNS.ChapterI.DiffeomorphicCubeData

open ANNS Bundle TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (f : M ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℝ),𝓘(ℝ,Fin n → ℝ)⟯ CompactCube.standardDomain n)

-- The actual diffeomorphism supplies all auxiliary topological and cover data.
example :
    letI : T2Space M := DiffeomorphicCube.hausdorff f
    ManifoldCompactDeRham.Cohomology (DiffeomorphicCube.adaptedCenters f)
      (DiffeomorphicCube.exhaustion f) n ≃ₗ[ℂ] ℂ := by
  letI : T2Space M := DiffeomorphicCube.hausdorff f
  exact DiffeomorphicCube.compactTopEquiv (DiffeomorphicCube.adaptedCenters f) f
    (DiffeomorphicCube.exhaustion f)

example :
    letI : T2Space M := DiffeomorphicCube.hausdorff f
    letI : SigmaCompactSpace M := DiffeomorphicCube.sigmaCompact f
    ∃ η : ManifoldCompactDeRham.cycles (DiffeomorphicCube.adaptedCenters f)
        (DiffeomorphicCube.exhaustion f) n,
      DiffeomorphicCube.integral (DiffeomorphicCube.adaptedCenters f) f
        (DiffeomorphicCube.exhaustion f) η.val=1 := by
  let : T2Space M := DiffeomorphicCube.hausdorff f
  let : SigmaCompactSpace M := DiffeomorphicCube.sigmaCompact f
  exact DiffeomorphicCube.exists_integral_one (DiffeomorphicCube.adaptedCenters f) f
    (DiffeomorphicCube.exhaustion f)
