module

public import ANNS.ChapterI.NativeIdentityOpenPeriodCochain
public import ANNS.ChapterI.NativePrimalPresheaf
public import ANNS.ChapterI.LinearOpenComplexComparison

/-! # Actual native scalar periods as a morphism of open cochain complexes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial

namespace ANNS.NativeIdentityFlat
open BundleConnection SmoothSingular

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def periodPresheafMap (p : ℕ) : LinearOpenPresheaf.Hom (NativePrimalPresheaf.presheaf A p)
    (SimplicialOpen.presheaf (subcomplex E M).ι p) where
  component U := openPeriodCochain c hc A ht D U p
  natural U V h α := openPeriodCochain_restriction c hc A ht D U V h p α

theorem periodPresheafMap_d (p : ℕ) (U : Opens M) (α : (NativePrimalPresheaf.presheaf A p).obj U) :
    (periodPresheafMap c hc A ht D (p+1)).component U
      ((NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A) p).component U α)=
        (SimplicialOpen.differential (subcomplex E M).ι p).component U
          ((periodPresheafMap c hc A ht D p).component U α) :=
  openPeriodCochain_d c hc A ht D U p α

theorem periodPresheafMap_cohomology (U : Opens M) (p : ℕ) :
    LinearOpenComplex.localMap (NativePrimalPresheaf.presheaf A)
      (NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A))
      (fun j V ↦ NativeOpenFlat.d_square c hc A V j)
      (SimplicialOpen.presheaf (subcomplex E M).ι)
      (SimplicialOpen.differential (subcomplex E M).ι)
      (SimplicialOpen.differential_square (subcomplex E M).ι)
      (periodPresheafMap c hc A ht D) (periodPresheafMap_d c hc A ht D) U p=
        openPeriodCohomology c hc A ht D U p := rfl

end ANNS.NativeIdentityFlat
