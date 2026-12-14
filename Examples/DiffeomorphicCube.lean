import ANNS.ChapterI.DiffeomorphicCubeCurrents

open Bundle Set
open scoped ContDiff Manifold
noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (A : ANNS.SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M)
    (f : M ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℝ),𝓘(ℝ,Fin n → ℝ)⟯ ANNS.CompactCube.standardDomain n)

example : ANNS.ManifoldCurrents.GeometricCohomology A K n 0 ≃ₗ[ℂ] ℂ :=
  ANNS.ManifoldCurrents.diffeomorphicCubeZeroEquiv A K f

example (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (ANNS.ManifoldCurrents.GeometricCohomology A K n q) :=
  ANNS.ManifoldCurrents.diffeomorphicCube_off_zero A K f q hq

example : Nonempty (ANNS.CompactCube.standardDomain 0) := ANNS.CompactCube.standardDomain_nonempty 0
