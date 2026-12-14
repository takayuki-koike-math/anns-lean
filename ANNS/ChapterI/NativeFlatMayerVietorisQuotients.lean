module

public import ANNS.ChapterI.NativeFlatPairCohomology
public import ANNS.ChapterI.NativeSignedPairCohomology
public import ANNS.ChapterI.CompactMayerVietorisQuotients

/-! # Actual native Mayer-Vietoris sequences on concrete quotient spaces

The maps are transported from the proved native short exact sequences,
using actual product projections and representative-preserving homology
equivalences. Exactness is equality of the real ranges and kernels.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

variable (U V : Opens M)

local instance flatQuotientSpaceAdd (W : Opens M) : ∀ p,AddCommGroup (Open.Space A W p) := fun _ ↦ inferInstance
local instance flatQuotientSpaceModule (W : Opens M) : ∀ p,Module ℂ (Open.Space A W p) := fun _ ↦ inferInstance
local instance flatQuotientCycleAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).addCommGroup
local instance flatQuotientCycleModule (W : Opens M) (p : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).module
local instance flatQuotientAdd (W : Opens M) (p : ℕ) : AddCommGroup (Cohomology c hc A W p) :=
  Submodule.Quotient.addCommGroup _
local instance flatQuotientModule (W : Opens M) (p : ℕ) : Module ℂ (Cohomology c hc A W p) :=
  Submodule.Quotient.module _

def diagonalOnQuotients (p : ℕ) : Cohomology c hc A (U ⊔ V) p →ₗ[ℂ]
    (Cohomology c hc A U p × Cohomology c hc A V p) :=
  CohomologyTransport.map (homologyEquiv c hc A (U ⊔ V) p) (pairCohomologyEquiv c hc A U V p)
    (diagonalCohomology c hc A U V p).hom

def differenceOnQuotients (p : ℕ) :
    (Cohomology c hc A U p × Cohomology c hc A V p) →ₗ[ℂ]
      Cohomology c hc A (U ⊓ V) p :=
  CohomologyTransport.map (pairCohomologyEquiv c hc A U V p) (homologyEquiv c hc A (U ⊓ V) p)
    (differenceCohomology c hc A U V p).hom

theorem diagonal_zero_injective : Function.Injective (diagonalOnQuotients c hc A U V 0) :=
  CohomologyTransport.injective _ _ _
    ((ModuleCat.mono_iff_injective _).mp (diagonal_zero_mono c hc A U V))



variable [T2Space M] [SigmaCompactSpace M]

def connectingOnQuotients (p : ℕ) : Cohomology c hc A (U ⊓ V) p →ₗ[ℂ]
    Cohomology c hc A (U ⊔ V) (p+1) :=
  CohomologyTransport.map (homologyEquiv c hc A (U ⊓ V) p) (homologyEquiv c hc A (U ⊔ V) (p+1))
    (connecting c hc A U V p).hom

theorem exact_quotients_at_pair (p : ℕ) :
    (diagonalOnQuotients c hc A U V p).range=(differenceOnQuotients c hc A U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_pair c hc A U V p).moduleCat_range_eq_ker

theorem exact_quotients_at_intersection (p : ℕ) :
    (differenceOnQuotients c hc A U V p).range=(connectingOnQuotients c hc A U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_intersection c hc A U V p).moduleCat_range_eq_ker

theorem exact_quotients_at_union (p : ℕ) :
    (connectingOnQuotients c hc A U V p).range=(diagonalOnQuotients c hc A U V (p+1)).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_union c hc A U V p).moduleCat_range_eq_ker

end ANNS.NativeOpenFlat
