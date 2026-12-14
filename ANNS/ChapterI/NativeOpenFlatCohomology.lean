module

public import ANNS.ChapterI.NativeOpenFlatComplex
public import ANNS.ChapterI.NonnegativeCohomologyEquiv
public import ANNS.ChapterI.NonnegativeCohomologyHomology

/-! # Native open flat cohomology: standard homology and the global endpoint

The kernel/image quotient agrees with mathlib's homology of the actual
open complex. On the top open it agrees with the previously constructed
global flat-bundle de Rham cohomology, with the same representative forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

abbrev Cohomology (U : Opens M) (p : ℕ) :=
  NonnegativeCohomology.Cohomology (d c hc A U) (d_square c hc A U) p

def homologyEquiv (U : Opens M) (p : ℕ) :
    (complex c hc A U).homology p ≃ₗ[ℂ] Cohomology c hc A U p :=
  NonnegativeCohomology.homologyEquiv (d c hc A U) (d_square c hc A U) p

def topCohomologyEquiv (p : ℕ) :
    Cohomology c hc A ⊤ p ≃ₗ[ℂ] FlatPrimalDeRham.Cohomology c hc A p :=
  NonnegativeCohomology.cohomologyEquiv (d c hc A ⊤) (d_square c hc A ⊤)
    (FlatPrimalDeRham.d c hc A) (FlatPrimalDeRham.d_square c hc A)
    (Open.globalEquiv A) (fun _ α ↦ Open.globalEquiv_d A (c.nativePrimalConnection hc A) α) p

theorem topCohomologyEquiv_classOf (p : ℕ)
    (α : NonnegativeCohomology.cycles (d c hc A ⊤) p) :
    topCohomologyEquiv c hc A p
      (NonnegativeCohomology.classOf (d c hc A ⊤) (d_square c hc A ⊤) p α)=
        FlatPrimalDeRham.classOf c hc A p
          (NonnegativeCohomology.cyclesEquiv (d c hc A ⊤) (FlatPrimalDeRham.d c hc A)
            (Open.globalEquiv A)
            (fun _ β ↦ Open.globalEquiv_d A (c.nativePrimalConnection hc A) β) p α) := rfl

end ANNS.NativeOpenFlat
