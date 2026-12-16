import ANNS.ChapterII.FaceNeighborhoodParallelSpaces
import ANNS.ChapterII.FaceNeighborhoodTowerBounded

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open scoped ContDiff Manifold
open SimplicialStars OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    [T2Space M] [SigmaCompactSpace M] {ι : Type} (T : Triangulation M ι) {Z : Set M}
open FrechetCech FrechetCech.Sequence
open FaceNeighborhood

include T in
example (hz : IsCompact Z) : Along.definition_3_111 Z (Parallel.sheaf c hc A) :=
  parallel_leray c hc A T hz

example (P : GoodFamily Z) (q : ℕ) :
    letI := (parallelScalars c hc A).spaces
    T2Space (Q (Parallel.sheaf c hc A) P.U q) :=
  (parallel_quotient c hc A P q).2.1

example (D : Tower Z) (q : ℕ) (hz : IsCompact Z) :
    letI := StrictPresentation.uniform
      (D.cohomology T (parallel_rigid c hc A) (parallelScalars c hc A) q hz)
    CompleteSpace (D.cohomology T (parallel_rigid c hc A) (parallelScalars c hc A) q hz) :=
  D.complete T _ _ (parallel_finite c hc A) q hz
