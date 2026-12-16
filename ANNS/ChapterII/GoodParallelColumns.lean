module

public import ANNS.ChapterII.GoodParallelLeray
public import ANNS.ChapterII.ConvexGoodComparison

/-! # II.3.83. Arbitrary good covers for the double complex of parallel sections -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.OrderedCech.Parallel
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {ι : Type} (U : ι → Opens M)

open Comparison

open TopologicalComparison ANNS.SimplicialStars
variable [T2Space M] [SigmaCompactSpace M]

variable (hU : ∀ q (t : Fin (q+1) → ι), (intersection U t : Set M).Nonempty →
    ContractibleSpace (intersection U t))

include hU in
theorem good_primitive (p q : ℕ) (a : Cochain A U (p+1) q)
    (ha : differential A (c.nativePrimalConnection hc A) U (p+1) q a=0) :
    ∃ b : Cochain A U p q,differential A (c.nativePrimalConnection hc A) U p q b=a := by
  have H : ∀ t : Fin (q+1) → ι,∃ b : Open.Space A (intersection U t) p,
      NativeOpenFlat.d c hc A (intersection U t) p b=a t := by
    intro t
    by_cases ht : (intersection U t : Set M).Nonempty
    · let := hU q t ht
      exact NativeOpenFlat.contractible_primitive c hc A (intersection U t) p (a t) (congrFun ha t)
    · exact ⟨0,(map_zero _).trans (empty_component A U (p+1) q a t ht).symm⟩
  choose b hb using H
  exact ⟨b,funext hb⟩
include hU in
theorem good_columns : (signedDiagram c hc A U).ColumnsExact := by
  intro q p a ha
  change (-1 : ℂ)^q • differential A (c.nativePrimalConnection hc A) U (p+1) q a=0 at ha
  have hclosed : differential A (c.nativePrimalConnection hc A) U (p+1) q a=0 :=
    (smul_eq_zero.mp ha).resolve_left (by simp)
  obtain ⟨b,hb⟩ := good_primitive c hc A U hU p q a hclosed
  refine ⟨(-1 : ℂ)^q • b,?_⟩
  change (-1 : ℂ)^q • differential A (c.nativePrimalConnection hc A) U p q ((-1 : ℂ)^q • b)=a
  rw [map_smul,hb,smul_smul,← mul_pow]
  simp


def goodTotal (m : ℕ) : ParallelCohomology c hc A U m ≃ₗ[ℂ]
    (signedDiagram c hc A U).total.Cohomology (signedDiagram c hc A U).d_square m :=
  (parallelGradedCohomologyEquiv c hc A U m).trans
    ((signedDiagram c hc A U).edgeComparisonEquiv (good_columns c hc A U hU) m)

def goodComparison (hu : iSup U = ⊤) (m : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A m ≃+ Hc (sheaf c hc A) U m :=
  ((globalTotalEquiv c hc A U hu m).trans (goodTotal c hc A U hU m).symm).toAddEquiv.trans
    (parallelEquiv c hc A U m)

end ANNS.ChapterII.OrderedCech.Parallel
