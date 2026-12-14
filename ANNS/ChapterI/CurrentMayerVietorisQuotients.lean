module

public import ANNS.ChapterI.CurrentPairCohomology
public import ANNS.ChapterI.CurrentMayerVietorisSequence
public import ANNS.ChapterI.CompactMayerVietorisQuotients

/-! # Mayer-Vietoris on the concrete LF-current quotients

All maps come from the actual restriction chain maps and the connecting
homomorphism. Exactness is expressed as equality of actual ranges and
kernels, in the same quotient groups used by the cube computation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory TopologicalSpace

namespace ANNS.CurrentMayerVietoris
open EuclideanCurrents

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U V : Opens E)

local instance instCurrentMVQuotientCyclesAdd (W : Opens E) (p : ℕ) : AddCommGroup (cycles (F := F) W p) :=
  (cycles (F := F) W p).addCommGroup
local instance instCurrentMVQuotientCyclesModule (W : Opens E) (p : ℕ) : Module ℂ (cycles (F := F) W p) :=
  (cycles (F := F) W p).module
local instance instCurrentMVQuotientAdd (W : Opens E) (p : ℕ) : AddCommGroup (Cohomology (F := F) W p) :=
  Submodule.Quotient.addCommGroup _
local instance instCurrentMVQuotientModule (W : Opens E) (p : ℕ) : Module ℂ (Cohomology (F := F) W p) :=
  Submodule.Quotient.module _

def restrictionOnQuotients (p : ℕ) : Cohomology (F := F) (U ⊔ V) p →ₗ[ℂ]
    (Cohomology (F := F) U p × Cohomology (F := F) V p) :=
  CohomologyTransport.map (homologyEquiv (U ⊔ V) p) (pairCohomologyEquiv U V p)
    (restrictionHomology U V p).hom

def differenceOnQuotients (p : ℕ) :
    (Cohomology (F := F) U p × Cohomology (F := F) V p) →ₗ[ℂ]
      Cohomology (F := F) (U ⊓ V) p :=
  CohomologyTransport.map (pairCohomologyEquiv U V p) (homologyEquiv (U ⊓ V) p)
    (differenceHomology U V p).hom

variable [FiniteDimensional ℝ E] [CompleteSpace F]

def connectingOnQuotients (p : ℕ) : Cohomology (F := F) (U ⊓ V) (p+1) →ₗ[ℂ]
    Cohomology (F := F) (U ⊔ V) p :=
  CohomologyTransport.map (homologyEquiv (U ⊓ V) (p+1)) (homologyEquiv (U ⊔ V) p)
    (connecting U V p).hom

theorem exact_quotients_at_pair (p : ℕ) :
    (restrictionOnQuotients (F := F) U V p).range=(differenceOnQuotients U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_pair (F := F) U V p).moduleCat_range_eq_ker

theorem exact_quotients_at_union (p : ℕ) :
    (connectingOnQuotients (F := F) U V p).range=(restrictionOnQuotients U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_union (F := F) U V p).moduleCat_range_eq_ker

theorem exact_quotients_at_intersection (p : ℕ) :
    (differenceOnQuotients (F := F) U V (p+1)).range=(connectingOnQuotients U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_intersection (F := F) U V p).moduleCat_range_eq_ker

end ANNS.CurrentMayerVietoris
