module

public import ANNS.ChapterI.CompactPairCohomology
public import ANNS.ChapterI.CompactMayerVietorisSequence

/-! # Mayer-Vietoris directly on the concrete compact form quotients

All three maps are transported from the proved exact sequence of actual
compact form complexes. Exactness is an equality of actual ranges and kernels.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace

namespace ANNS.CohomologyTransport

variable {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup A'] [Module ℂ A']
    [AddCommGroup B'] [Module ℂ B'] [AddCommGroup C'] [Module ℂ C']

def map (eA : A ≃ₗ[ℂ] A') (eB : B ≃ₗ[ℂ] B') (f : A →ₗ[ℂ] B) : A' →ₗ[ℂ] B' :=
  eB.toLinearMap.comp (f.comp eA.symm.toLinearMap)

theorem injective (eA : A ≃ₗ[ℂ] A') (eB : B ≃ₗ[ℂ] B') (f : A →ₗ[ℂ] B)
    (hf : Function.Injective f) : Function.Injective (map eA eB f) :=
  eB.injective.comp (hf.comp eA.symm.injective)

theorem exact (eA : A ≃ₗ[ℂ] A') (eB : B ≃ₗ[ℂ] B') (eC : C ≃ₗ[ℂ] C')
    (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] C) (h : f.range=g.ker) :
    (map eA eB f).range=(map eB eC g).ker := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    have hg : g (f (eA.symm a))=0 := by
      change f (eA.symm a) ∈ g.ker
      rw [← h]
      exact ⟨eA.symm a,rfl⟩
    change eC (g (eB.symm (eB (f (eA.symm a)))))=0
    rw [eB.symm_apply_apply,hg,map_zero]
  · intro hx
    change eC (g (eB.symm x))=0 at hx
    have hg : g (eB.symm x)=0 := by
      apply eC.injective
      simpa only [map_zero] using hx
    have hr : eB.symm x ∈ f.range := h.symm ▸ hg
    obtain ⟨a,ha⟩ := hr
    refine ⟨eA a,?_⟩
    change eB (f (eA.symm (eA a)))=x
    rw [eA.symm_apply_apply,ha,eB.apply_symm_apply]

end ANNS.CohomologyTransport

namespace ANNS.CompactFormInclusion
open CompactDeRham

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U V : Opens E)

def diagonalOnQuotients (p : ℕ) : Cohomology (F := F) (U ⊓ V) p →ₗ[ℂ]
    (Cohomology (F := F) U p × Cohomology (F := F) V p) :=
  CohomologyTransport.map (homologyEquiv (U ⊓ V) p) (pairCohomologyEquiv U V p)
    (diagonalCohomology U V p).hom

def differenceOnQuotients (p : ℕ) :
    (Cohomology (F := F) U p × Cohomology (F := F) V p) →ₗ[ℂ]
      Cohomology (F := F) (U ⊔ V) p :=
  CohomologyTransport.map (pairCohomologyEquiv U V p) (homologyEquiv (U ⊔ V) p)
    (differenceCohomology U V p).hom

theorem diagonal_zero_injective : Function.Injective (diagonalOnQuotients (F := F) U V 0) :=
  CohomologyTransport.injective _ _ _
    ((ModuleCat.mono_iff_injective _).mp (diagonal_zero_mono (F := F) U V))

variable [FiniteDimensional ℝ E]

def connectingOnQuotients (p : ℕ) : Cohomology (F := F) (U ⊔ V) p →ₗ[ℂ]
    Cohomology (F := F) (U ⊓ V) (p+1) :=
  CohomologyTransport.map (homologyEquiv (U ⊔ V) p) (homologyEquiv (U ⊓ V) (p+1))
    (connecting U V p).hom

theorem exact_quotients_at_pair (p : ℕ) :
    (diagonalOnQuotients (F := F) U V p).range=(differenceOnQuotients U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_pair (F := F) U V p).moduleCat_range_eq_ker

theorem exact_quotients_at_union (p : ℕ) :
    (differenceOnQuotients (F := F) U V p).range=(connectingOnQuotients U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_union (F := F) U V p).moduleCat_range_eq_ker

theorem exact_quotients_at_intersection (p : ℕ) :
    (connectingOnQuotients (F := F) U V p).range=(diagonalOnQuotients U V (p+1)).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_intersection (F := F) U V p).moduleCat_range_eq_ker

end ANNS.CompactFormInclusion
