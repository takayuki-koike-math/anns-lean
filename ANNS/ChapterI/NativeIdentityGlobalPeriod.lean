module

public import ANNS.ChapterI.NativeIdentityPeriodGeneral
public import ANNS.ChapterI.SmoothSingularOrdinaryPeriods

/-! # The global period map is the original scalar integral

The top-open native form is identified with the original chart-defined
scalar form. The cochain square commutes by equality on the actual
simplex image, hence descends to the literal quotient maps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial

namespace ANNS.NativeIdentityFlat
open BundleConnection SmoothSingular SimplicialCochains

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

theorem topScalarPeriodCochain (p : ℕ) (α : Primal.Open.Space A ⊤ p) :
    cochainIso ℂ (SimplicialOpen.wholeIso (subcomplex E M).ι) p
      (periodCochain D p (scalarFormsEquiv c hc A ht D p (Primal.Open.globalEquiv A p α)))=
        openPeriodCochain c hc A ht D ⊤ p α := by
  funext s
  change simplexPeriod c hc A ht D (simplexOfSubset s) (Primal.Open.globalEquiv A p α)=
    openSimplexPeriod c hc A ht D ⊤ (simplexOfSubset s) (simplexOfSubset_mem s) α
  exact (openSimplexPeriod_eq_global c hc A ht D ⊤ _ _ α _ (fun _ ↦ rfl)).symm

def topScalarCohomologyEquiv (p : ℕ) : NativeOpenFlat.Cohomology c hc A ⊤ p ≃ₗ[ℂ]
    ManifoldDeRham.Cohomology D p :=
  (NativeOpenFlat.topCohomologyEquiv c hc A p).trans (scalarCohomologyEquiv c hc A ht D p)

theorem topScalarPeriodCohomology (p : ℕ) (x : NativeOpenFlat.Cohomology c hc A ⊤ p) :
    cohomologyIso ℂ (SimplicialOpen.wholeIso (subcomplex E M).ι) p
      (periodCohomology D p (topScalarCohomologyEquiv c hc A ht D p x))=
        openPeriodCohomology c hc A ht D ⊤ p x := by
  refine Quotient.inductionOn x ?_
  intro α
  apply congrArg (NonnegativeCohomology.classOf
    (differential (subsetSimplicial E M (Set.univ : Set M)) ℂ)
    (differential_square (subsetSimplicial E M (Set.univ : Set M)) ℂ) p)
  apply Subtype.ext
  exact topScalarPeriodCochain c hc A ht D p α.val

include c hc A ht in
theorem originalScalarPeriod_bijective (p : ℕ) : Function.Bijective (periodCohomology D p) := by
  let P := topScalarCohomologyEquiv c hc A ht D p
  let Q := cohomologyIso ℂ (SimplicialOpen.wholeIso (subcomplex E M).ι) p
  have hb := openPeriodCohomology_general_bijective c hc A ht D ⊤ p
  constructor
  · intro x y hxy
    apply P.symm.injective
    apply hb.1
    rw [← topScalarPeriodCohomology,← topScalarPeriodCohomology]
    change Q (periodCohomology D p (P (P.symm x)))=Q (periodCohomology D p (P (P.symm y)))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hxy]
  · intro y
    obtain ⟨x,hx⟩ := hb.2 (Q y)
    refine ⟨P x,Q.injective ?_⟩
    exact (topScalarPeriodCohomology c hc A ht D p x).trans hx

include c hc A ht in
theorem originalScalarOrdinaryPeriod_bijective (p : ℕ) :
    Function.Bijective (ordinaryPeriodCohomology D p) :=
  (ordinaryPeriod_bijective_iff D p).mpr (originalScalarPeriod_bijective c hc A ht D p)

end ANNS.NativeIdentityFlat
