module

public import ANNS.ChapterI.NativeIdentityCechConstants
public import ANNS.ChapterI.NativeCechAllDegrees
public import ANNS.ChapterI.SmallSingularCechComparison
public import ANNS.ChapterI.SimplicialCochainCoefficients

/-! # General-manifold identity-transition de Rham and constant Cech cohomology

The coefficient identification is the actual constant-section map and
commutes with the actual restriction coboundaries. It connects the
existing general-manifold de Rham comparison with small singular
cohomology, without assuming a final comparison isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace CategoryTheory
open scoped ContDiff Manifold BigOperators Classical

namespace ANNS.NativeIdentityFlat
open BundleConnection.Primal NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    {κ : Type*} (U : κ → Opens M)

theorem constantCochain_coboundary (q : ℕ)
    (a : CechCochains.Cochain (fun i ↦ (U i : Set M)) (Fin r → ℂ) q) :
    constantCochain c hc A ht U (q+1)
        (CechComplexCoefficients.differential (fun i ↦ (U i : Set M)) (Fin r → ℂ) q a)=
      coboundary A U 0 q (constantCochain c hc A ht U q a) := by
  funext t
  by_cases h : (intersection U t : Set M).Nonempty
  · let τ : CechCochains.Tuple (fun i ↦ (U i : Set M)) (q+1) := ⟨t,h⟩
    rw [constantCochain_apply c hc A ht U (q+1) _ τ,coboundary_apply]
    change (constantLM c hc A ht (intersection U t))
      (CechComplexCoefficients.differential (fun i ↦ (U i : Set M)) (Fin r → ℂ) q a τ)=_
    rw [CechComplexCoefficients.differential_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    have he : constantCochain c hc A ht U q a (t ∘ i.succAbove)=
        constantForm c hc A ht (intersection U (t ∘ i.succAbove))
          (a (CechCochains.omitIndex _ i τ)) :=
      constantCochain_apply c hc A ht U q a (CechCochains.omitIndex _ i τ)
    rw [he,restriction_constant]
    rfl
  · exact (empty_component A U 0 (q+1)
      (constantCochain c hc A ht U (q+1)
        (CechComplexCoefficients.differential (fun i ↦ (U i : Set M)) (Fin r → ℂ) q a)) t h).trans
        (empty_component A U 0 (q+1)
          (coboundary A U 0 q (constantCochain c hc A ht U q a)) t h).symm

variable (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty → ContractibleSpace (intersection U t))

theorem constantParallelEquiv_d (q : ℕ)
    (a : CechCochains.Cochain (fun i ↦ (U i : Set M)) (Fin r → ℂ) q) :
    constantParallelEquiv c hc A ht U j hj hU (q+1)
        (CechComplexCoefficients.differential (fun i ↦ (U i : Set M)) (Fin r → ℂ) q a)=
      NativeCechFlat.parallelCoboundary c hc A U q (constantParallelEquiv c hc A ht U j hj hU q a) :=
  Subtype.ext (constantCochain_coboundary c hc A ht U q a)

def constantParallelCohomologyEquiv (q : ℕ) :
    CechComplexCoefficients.Cohomology (fun i ↦ (U i : Set M)) (Fin r → ℂ) q ≃ₗ[ℂ]
      NativeCechFlat.ParallelCohomology c hc A U q :=
  NonnegativeCohomology.cohomologyEquiv
    (CechComplexCoefficients.differential (fun i ↦ (U i : Set M)) (Fin r → ℂ))
    (CechComplexCoefficients.differential_square (fun i ↦ (U i : Set M)) (Fin r → ℂ))
    (NativeCechFlat.parallelCoboundary c hc A U) (NativeCechFlat.parallelCoboundary_square c hc A U)
    (constantParallelEquiv c hc A ht U j hj hU) (constantParallelEquiv_d c hc A ht U j hj hU) q

include hU in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem singularGoodCover (q : ℕ) (t : Fin (q+1) → κ) :
    (⋂ i,(U (t i) : Set M)).Nonempty → ContractibleSpace (⋂ i,(U (t i) : Set M)) := by
  have h : (⋂ i,(U (t i) : Set M))=(intersection U t : Set M) := by ext x; simp [intersection]
  rw [h]
  exact hU q t

variable [T2Space M] [SigmaCompactSpace M]

def deRhamConstantCechEquiv (q : ℕ) : NativeOpenFlat.Cohomology c hc A (ambient U) q ≃ₗ[ℂ]
    CechComplexCoefficients.Cohomology (fun i ↦ (U i : Set M)) (Fin r → ℂ) q :=
  (NativeCechFlat.deRhamCechEquiv c hc A U j hj hU q).trans
    (constantParallelCohomologyEquiv c hc A ht U j hj hU q).symm

def deRhamSmallSingularEquiv (q : ℕ) : NativeOpenFlat.Cohomology c hc A (ambient U) q ≃ₗ[ℂ]
    SimplicialCochains.Cohomology (SmallSingular.cover M (fun i ↦ (U i : Set M)) : SSet) (Fin r → ℂ) q :=
  (deRhamConstantCechEquiv c hc A ht U j hj hU q).trans
    (SmallSingular.goodCoverCechEquiv M (fun i ↦ (U i : Set M)) (Fin r → ℂ) (singularGoodCover U hU) q).symm

def globalDeRhamSmallSingularEquiv (hcover : ambient U=⊤) (q : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ]
      SimplicialCochains.Cohomology (SmallSingular.cover M (fun i ↦ (U i : Set M)) : SSet) (Fin r → ℂ) q := by
  have e := deRhamSmallSingularEquiv c hc A ht U j hj hU q
  rw [hcover] at e
  exact (NativeOpenFlat.topCohomologyEquiv c hc A q).symm.trans e

end ANNS.NativeIdentityFlat

namespace ANNS.NativeIdentityFlat
open BundleConnection.Primal NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    {κ : Type*} (U : κ → Opens M)
    (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty → ContractibleSpace (intersection U t))
    [T2Space M] [SigmaCompactSpace M]

/-- The rank-one result has literal complex coefficients on actual small singular simplices. -/
def globalDeRhamSmallSingularScalarEquiv (hcover : ambient U=⊤) (q : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ]
      SimplicialCochains.Cohomology (SmallSingular.cover M (fun i ↦ (U i : Set M)) : SSet) ℂ q :=
  (globalDeRhamSmallSingularEquiv c hc A ht U j hj hU hcover q).trans
    (SimplicialCochains.rankOneCohomologyEquiv _ q)

end ANNS.NativeIdentityFlat
