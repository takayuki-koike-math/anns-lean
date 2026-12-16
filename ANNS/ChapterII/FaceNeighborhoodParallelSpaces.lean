module

public import ANNS.ChapterII.FaceNeighborhoodParallel
public import ANNS.ChapterII.CechSectionDimensions

/-! # ANNS II.3.118. All flat coefficient stages have finite-dimensional Hausdorff quotients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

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


def parallelScalars : Scalars (Parallel.sheaf c hc A) where
  modC U := inferInstanceAs (Module ℂ (Parallel.sectionGroup c hc A U))
  smul := by
    intro U V h z s
    apply Subtype.ext
    exact map_smul (Open.restriction A U V h) z
      (show Parallel.sectionGroup c hc A V from s).val

def coordinates (U : Opens M) [ContractibleSpace U] :
    letI := (parallelScalars c hc A).spaces
    S (Parallel.sheaf c hc A).obj U ≃ₗ[ℂ] Fin r → ℂ :=
  (NonnegativeCohomology.zeroEquiv _ (NativeOpenFlat.d_square c hc A U)).symm.trans
    (NativeOpenFlat.contractibleZeroEquiv c hc A U)

theorem parallel_finite : (parallelScalars c hc A).FiniteOnContractibles := by
  intro U hu
  let := (parallelScalars c hc A).spaces
  exact FiniteDimensional.of_injective (coordinates c hc A U).toLinearMap
    (coordinates c hc A U).injective

variable (P : GoodFamily Z) (q : ℕ)

theorem parallel_quotient :
    letI := (parallelScalars c hc A).spaces
    FiniteDimensional ℂ (Q (Parallel.sheaf c hc A) P.U q) ∧
    T2Space (Q (Parallel.sheaf c hc A) P.U q) ∧
    letI := ANNS.Frechet.quotientUniformity (Bc (Parallel.sheaf c hc A) P.U q)
    Frechet (Q (Parallel.sheaf c hc A) P.U q) := by
  have := P.finite
  let v := parallelScalars c hc A
  have h := parallel_finite c hc A
  exact ⟨v.quotient_finite h P.good q,v.hausdorff h P.good q,v.finite_frechet h P.good q⟩

theorem parallel_limit (D : Tower Z) (hZ : IsCompact Z) :
    letI := (parallelScalars c hc A).spaces
    Function.Bijective (toCenter (D.stages T (parallel_rigid c hc A))
      (D.smaller T (parallel_rigid c hc A)) q) :=
  letI := (parallelScalars c hc A).spaces
  parallel_comparison c hc A T D hZ q

end ANNS.ChapterII.FaceNeighborhood
