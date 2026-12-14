module

public import ANNS.ChapterI.OpenFormMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The actual ordinary de Rham complex and its Mayer-Vietoris chain maps

The differential is the actual exterior derivative on smooth open-domain forms.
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

namespace ANNS.OpenDeRham

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

abbrev Space (U : Opens E) (p : ℕ) := OpenEuclideanForms.Space (F := F) U p

def d (U : Opens E) (p : ℕ) : Space (F := F) U p →ₗ[ℂ] Space (F := F) U (p+1) :=
  OpenEuclideanForms.d U

def complex (U : Opens E) : CochainComplex (ModuleCat.{max u v} ℂ) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of ℂ (Space (F := F) U p))
    (fun p ↦ ModuleCat.ofHom (d U p)) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact OpenEuclideanForms.d_square U)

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
      · exact OpenEuclideanForms.d_square U η.1
      · exact OpenEuclideanForms.d_square V η.2)

end ANNS.OpenDeRham

namespace ANNS.OpenFormRestriction
open OpenDeRham

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U V : Opens E)

theorem diagonal_d (p : ℕ) (η : Space (F := F) (U ⊔ V) p) :
    pairD U V p (diagonal U V p η)=diagonal U V (p+1) (d (U ⊔ V) p η) := by
  apply Prod.ext
  · exact restriction_d U (U ⊔ V) le_sup_left η
  · exact restriction_d V (U ⊔ V) le_sup_right η

theorem difference_d (p : ℕ) (η : Space (F := F) U p × Space (F := F) V p) :
    d (U ⊓ V) p (difference U V p η)=difference U V (p+1) (pairD U V p η) := by
  change d (U ⊓ V) p (restriction (U ⊓ V) U inf_le_left η.1-
    restriction (U ⊓ V) V inf_le_right η.2)=_
  change OpenEuclideanForms.d (U ⊓ V) _=_
  rw [map_sub,restriction_d,restriction_d]
  rfl

def diagonalMap : complex (F := F) (U ⊔ V) ⟶ pairComplex (F := F) U V :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (diagonal U V p)) (fun p ↦ by
    simp only [complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact diagonal_d U V p)

def differenceMap : pairComplex (F := F) U V ⟶ complex (F := F) (U ⊓ V) :=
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

end ANNS.OpenFormRestriction
