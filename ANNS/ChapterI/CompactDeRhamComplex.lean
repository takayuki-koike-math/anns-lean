module

public import ANNS.ChapterI.CompactFormMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The actual compact de Rham complex and its Mayer-Vietoris chain maps

The differential is the already constructed continuous exterior derivative.
The complexes and chain maps are objects in mathlib's category of complexes
of complex vector spaces, ready for its homology-sequence machinery.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactDeRham

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def complex (U : Opens E) : CochainComplex (ModuleCat.{max u v} ℂ) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of ℂ (Space (F := F) U p))
    (fun p ↦ ModuleCat.ofHom (d U p)) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact ExteriorDerivative.testD_square E F p U)

def pairD (U V : Opens E) (p : ℕ) :
    (Space (F := F) U p × Space (F := F) V p) →ₗ[ℂ]
      (Space (F := F) U (p+1) × Space (F := F) V (p+1)) :=
  (d U p).prodMap (d V p)

def pairComplex (U V : Opens E) : CochainComplex (ModuleCat.{max u v} ℂ) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of ℂ (Space (F := F) U p × Space (F := F) V p))
    (fun p ↦ ModuleCat.ofHom (pairD U V p)) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro η
      apply Prod.ext
      · exact ExteriorDerivative.testD_square E F p U η.1
      · exact ExteriorDerivative.testD_square E F p V η.2)

end ANNS.CompactDeRham

namespace ANNS.CompactFormInclusion
open CompactDeRham

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U V : Opens E)

theorem diagonal_d (p : ℕ) (η : Space (F := F) (U ⊓ V) p) :
    pairD U V p (diagonal U V p η)=diagonal U V (p+1) (d (U ⊓ V) p η) := by
  apply Prod.ext
  · exact inclusion_d (U ⊓ V) U inf_le_left η
  · exact inclusion_d (U ⊓ V) V inf_le_right η

theorem difference_d (p : ℕ) (η : Space (F := F) U p × Space (F := F) V p) :
    d (U ⊔ V) p (difference U V p η)=difference U V (p+1) (pairD U V p η) := by
  change d (U ⊔ V) p (inclusion U (U ⊔ V) le_sup_left η.1-
    inclusion V (U ⊔ V) le_sup_right η.2)=_
  rw [map_sub,inclusion_d,inclusion_d]
  rfl

def diagonalMap : complex (F := F) (U ⊓ V) ⟶ pairComplex (F := F) U V :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (diagonal U V p)) (fun p ↦ by
    simp only [complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact diagonal_d U V p)

def differenceMap : pairComplex (F := F) U V ⟶ complex (F := F) (U ⊔ V) :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (difference U V p)) (fun p ↦ by
    simp only [complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact difference_d U V p)

def shortComplex : ShortComplex (CochainComplex (ModuleCat.{max u v} ℂ) ℕ) :=
  ShortComplex.mk (diagonalMap (F := F) U V) (differenceMap (F := F) U V) (by
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact difference_diagonal U V p)

variable [FiniteDimensional ℝ E]

theorem shortComplex_shortExact : (shortComplex (F := F) U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro p
  refine { exact := ?_,mono_f := ?_,epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro η hη
    exact (show η ∈ (diagonal (F := F) U V p).range from
      (range_diagonal (F := F) U V p).symm ▸ hη)
  · exact (ModuleCat.mono_iff_injective _).mpr (diagonal_injective U V p)
  · exact (ModuleCat.epi_iff_surjective _).mpr (difference_surjective U V p)

end ANNS.CompactFormInclusion
