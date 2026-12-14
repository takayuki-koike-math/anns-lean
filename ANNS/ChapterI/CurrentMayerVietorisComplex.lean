module

public import ANNS.ChapterI.CurrentMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The actual LF-current chain complexes and Mayer-Vietoris maps

The index is test degree, so the current transpose is a chain differential.
Restriction commutes with it by the proved exterior-derivative identity.
The short exactness is the constructed continuous partition argument.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open CategoryTheory TopologicalSpace

namespace ANNS.EuclideanCurrents

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def complex (U : Opens E) : ChainComplex (ModuleCat.{max u v} ℂ) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of ℂ (Current (F := F) U p))
    (fun p ↦ ModuleCat.ofHom (differential (F := F) U p).toLinearMap) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact ContinuousDualComplex.differential_square (fun k ↦ ExteriorDerivative.testD E F k U)
        (fun p ↦ ExteriorDerivative.testD_comp_testD E F p U) p)

def pairD (U V : Opens E) (p : ℕ) :
    (Current (F := F) U (p+1) × Current (F := F) V (p+1)) →L[ℂ]
      (Current (F := F) U p × Current (F := F) V p) :=
  (differential U p).prodMap (differential V p)

def pairComplex (U V : Opens E) : ChainComplex (ModuleCat.{max u v} ℂ) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of ℂ (Current (F := F) U p × Current (F := F) V p))
    (fun p ↦ ModuleCat.ofHom (pairD (F := F) U V p).toLinearMap) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro T
      apply Prod.ext
      · exact ContinuousDualComplex.differential_square (fun k ↦ ExteriorDerivative.testD E F k U)
          (fun p ↦ ExteriorDerivative.testD_comp_testD E F p U) p T.1
      · exact ContinuousDualComplex.differential_square (fun k ↦ ExteriorDerivative.testD E F k V)
          (fun p ↦ ExteriorDerivative.testD_comp_testD E F p V) p T.2)

end ANNS.EuclideanCurrents

namespace ANNS.CurrentMayerVietoris
open EuclideanCurrents

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U V : Opens E)

theorem restriction_d (h : U ≤ V) (p : ℕ) (T : Current (F := F) V (p+1)) :
    differential U p (restriction U V (p+1) h T)=restriction U V p h (differential V p T) := by
  apply ContinuousLinearMap.ext
  intro η
  exact congrArg T (CompactFormInclusion.inclusion_d U V h η).symm

theorem pairRestriction_d (p : ℕ) (T : Current (F := F) (U ⊔ V) (p+1)) :
    pairD U V p (pairRestriction U V (p+1) T)=pairRestriction U V p (differential (U ⊔ V) p T) := by
  apply Prod.ext
  · exact restriction_d U (U ⊔ V) le_sup_left p T
  · exact restriction_d V (U ⊔ V) le_sup_right p T

theorem difference_d (p : ℕ) (T : Current (F := F) U (p+1) × Current (F := F) V (p+1)) :
    differential (U ⊓ V) p (difference U V (p+1) T)=difference U V p (pairD U V p T) := by
  change differential (U ⊓ V) p (restriction (U ⊓ V) U (p+1) inf_le_left T.1-
    restriction (U ⊓ V) V (p+1) inf_le_right T.2)=_
  rw [map_sub,restriction_d,restriction_d]
  rfl

def restrictionMap : complex (F := F) (U ⊔ V) ⟶ pairComplex (F := F) U V :=
  ChainComplex.ofHom (fun p ↦ ModuleCat.ofHom (pairRestriction (F := F) U V p).toLinearMap) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact pairRestriction_d U V p)

def differenceMap : pairComplex (F := F) U V ⟶ complex (F := F) (U ⊓ V) :=
  ChainComplex.ofHom (fun p ↦ ModuleCat.ofHom (difference (F := F) U V p).toLinearMap) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact difference_d U V p)

def shortComplex : ShortComplex (ChainComplex (ModuleCat.{max u v} ℂ) ℕ) :=
  ShortComplex.mk (restrictionMap (F := F) U V) (differenceMap (F := F) U V) (by
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact difference_pairRestriction U V p)

variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem shortComplex_shortExact : (shortComplex (F := F) U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro p
  obtain ⟨hi,he,hs⟩ := short_exact (F := F) U V p
  refine { exact := ?_,mono_f := ?_,epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro T hT
    exact (show T ∈ (pairRestriction (F := F) U V p).range from he.symm ▸ hT)
  · exact (ModuleCat.mono_iff_injective _).mpr hi
  · exact (ModuleCat.epi_iff_surjective _).mpr hs

end ANNS.CurrentMayerVietoris
