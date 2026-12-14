module

public import ANNS.ChapterI.CurrentMayerVietorisComplex
public import Mathlib.Algebra.Homology.HomologySequence

/-! # The long exact Mayer-Vietoris sequence for actual LF currents

This is mathlib homology of the actual restriction short exact sequence.
The boundary lowers test degree, corresponding to raising current degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace

namespace ANNS.CurrentMayerVietoris
open EuclideanCurrents

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] (U V : Opens E)

def connecting (p : ℕ) : (complex (F := F) (U ⊓ V)).homology (p+1) ⟶
    (complex (F := F) (U ⊔ V)).homology p :=
  (shortComplex_shortExact (F := F) U V).δ (p+1) p rfl

def restrictionHomology (p : ℕ) : (complex (F := F) (U ⊔ V)).homology p ⟶
    (pairComplex (F := F) U V).homology p :=
  HomologicalComplex.homologyMap (restrictionMap (F := F) U V) p

def differenceHomology (p : ℕ) : (pairComplex (F := F) U V).homology p ⟶
    (complex (F := F) (U ⊓ V)).homology p :=
  HomologicalComplex.homologyMap (differenceMap (F := F) U V) p

theorem connecting_restriction (p : ℕ) :
    connecting (F := F) U V p ≫ restrictionHomology U V p=0 :=
  (shortComplex_shortExact (F := F) U V).δ_comp (p+1) p rfl

theorem difference_connecting (p : ℕ) :
    differenceHomology (F := F) U V (p+1) ≫ connecting U V p=0 :=
  (shortComplex_shortExact (F := F) U V).comp_δ (p+1) p rfl

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem restriction_difference (p : ℕ) :
    restrictionHomology (F := F) U V p ≫ differenceHomology U V p=0 := by
  change HomologicalComplex.homologyMap (shortComplex (F := F) U V).f p ≫
    HomologicalComplex.homologyMap (shortComplex (F := F) U V).g p=0
  rw [← HomologicalComplex.homologyMap_comp,(shortComplex (F := F) U V).zero,
    HomologicalComplex.homologyMap_zero]

theorem exact_at_union (p : ℕ) :
    (ShortComplex.mk _ _ (connecting_restriction (F := F) U V p)).Exact :=
  (shortComplex_shortExact (F := F) U V).homology_exact₁ (p+1) p rfl

theorem exact_at_pair (p : ℕ) :
    (ShortComplex.mk _ _ (restriction_difference (F := F) U V p)).Exact :=
  (shortComplex_shortExact (F := F) U V).homology_exact₂ p

theorem exact_at_intersection (p : ℕ) :
    (ShortComplex.mk _ _ (difference_connecting (F := F) U V p)).Exact :=
  (shortComplex_shortExact (F := F) U V).homology_exact₃ (p+1) p rfl

end ANNS.CurrentMayerVietoris
