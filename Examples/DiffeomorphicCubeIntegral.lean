import ANNS.ChapterI.DiffeomorphicCubeDeRham

open Bundle TopologicalSpace ANNS
open scoped ContDiff Manifold
noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [SigmaCompactSpace M]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (f : M ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℝ),𝓘(ℝ,Fin n → ℝ)⟯ CompactCube.standardDomain n)
    (K : CompactExhaustion M)

example : ManifoldDeRham.Cohomology A 0 ≃ₗ[ℂ] ℂ := DiffeomorphicCube.ordinaryZeroEquiv A f

example (p : ℕ) : Subsingleton (ManifoldDeRham.Cohomology A (p+1)) :=
  DiffeomorphicCube.ordinary_positive A f p

example : ManifoldCompactDeRham.Cohomology A K n ≃ₗ[ℂ] ℂ :=
  DiffeomorphicCube.compactTopEquiv A f K

example (η : ManifoldCompactDeRham.cycles A K n) :
    DiffeomorphicCube.integral A f K η.val=0 ↔ η ∈ ManifoldCompactDeRham.boundaries A K n :=
  DiffeomorphicCube.integral_zero_iff_boundary A f K η

example : ∃ η : ManifoldCompactDeRham.cycles A K n,DiffeomorphicCube.integral A f K η.val=1 :=
  DiffeomorphicCube.exists_integral_one A f K

example (η : ManifoldCompactDeRham.cycles A K n)
    (hη : DiffeomorphicCube.integral A f K η.val=1)
    (q : ManifoldCompactDeRham.Cohomology A K n) :
    q=(DiffeomorphicCube.compactTopEquiv A f K q) • ManifoldCompactDeRham.classOf A K n η :=
  DiffeomorphicCube.integral_one_generator A f K η hη q

-- The statement also permits n = 0; no positive-dimension premise is hidden.
example : ContractibleSpace (CompactCube.standardDomain 0) := CompactCube.standardDomain_contractible 0
