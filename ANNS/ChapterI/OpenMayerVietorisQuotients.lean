module

public import ANNS.ChapterI.OpenPairCohomology
public import ANNS.ChapterI.OpenMayerVietorisSequence
public import ANNS.ChapterI.CompactMayerVietorisQuotients

/-! # Mayer-Vietoris directly on the concrete ordinary form quotients

All three maps are transported from the proved exact sequence of actual
ordinary form complexes. Exactness is an equality of actual ranges and kernels.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace

namespace ANNS.OpenFormRestriction
open OpenDeRham

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U V : Opens E)

def diagonalOnQuotients (p : ℕ) : Cohomology (F := F) (U ⊔ V) p →ₗ[ℂ]
    (Cohomology (F := F) U p × Cohomology (F := F) V p) :=
  CohomologyTransport.map (homologyEquiv (U ⊔ V) p) (pairCohomologyEquiv U V p)
    (diagonalCohomology U V p).hom

def differenceOnQuotients (p : ℕ) :
    (Cohomology (F := F) U p × Cohomology (F := F) V p) →ₗ[ℂ]
      Cohomology (F := F) (U ⊓ V) p :=
  CohomologyTransport.map (pairCohomologyEquiv U V p) (homologyEquiv (U ⊓ V) p)
    (differenceCohomology U V p).hom

theorem diagonal_zero_injective : Function.Injective (diagonalOnQuotients (F := F) U V 0) :=
  CohomologyTransport.injective _ _ _
    ((ModuleCat.mono_iff_injective _).mp (diagonal_zero_mono (F := F) U V))

variable [FiniteDimensional ℝ E]

def connectingOnQuotients (p : ℕ) : Cohomology (F := F) (U ⊓ V) p →ₗ[ℂ]
    Cohomology (F := F) (U ⊔ V) (p+1) :=
  CohomologyTransport.map (homologyEquiv (U ⊓ V) p) (homologyEquiv (U ⊔ V) (p+1))
    (connecting U V p).hom

theorem exact_quotients_at_pair (p : ℕ) :
    (diagonalOnQuotients (F := F) U V p).range=(differenceOnQuotients U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_pair (F := F) U V p).moduleCat_range_eq_ker

theorem exact_quotients_at_intersection (p : ℕ) :
    (differenceOnQuotients (F := F) U V p).range=(connectingOnQuotients U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_intersection (F := F) U V p).moduleCat_range_eq_ker

theorem exact_quotients_at_union (p : ℕ) :
    (connectingOnQuotients (F := F) U V p).range=(diagonalOnQuotients U V (p+1)).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_union (F := F) U V p).moduleCat_range_eq_ker

end ANNS.OpenFormRestriction
