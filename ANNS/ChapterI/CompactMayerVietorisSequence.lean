module

public import ANNS.ChapterI.CompactDeRhamComplex
public import Mathlib.Algebra.Homology.HomologySequence

/-! # Mayer-Vietoris for the actual compactly supported de Rham complex

This applies mathlib's homology-sequence theorem to the short exact sequence
proved using actual smooth partitions of unity. No exactness or connecting
homomorphism is supplied as an external assumption. The middle complex is the
degreewise product of the compact form complexes on the two open sets.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace

namespace ANNS.CompactFormInclusion
open CompactDeRham

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (U V : Opens E)

def connecting (p : ℕ) : (complex (F := F) (U ⊔ V)).homology p ⟶
    (complex (F := F) (U ⊓ V)).homology (p+1) :=
  (shortComplex_shortExact (F := F) U V).δ p (p+1) rfl

def diagonalCohomology (p : ℕ) : (complex (F := F) (U ⊓ V)).homology p ⟶
    (pairComplex (F := F) U V).homology p :=
  HomologicalComplex.homologyMap (diagonalMap (F := F) U V) p

def differenceCohomology (p : ℕ) : (pairComplex (F := F) U V).homology p ⟶
    (complex (F := F) (U ⊔ V)).homology p :=
  HomologicalComplex.homologyMap (differenceMap (F := F) U V) p

omit [FiniteDimensional ℝ E] in
theorem diagonal_zero_mono : Mono (diagonalCohomology (F := F) U V 0) := by
  let : Mono ((diagonalMap (F := F) U V).f 0) :=
    (ModuleCat.mono_iff_injective _).mpr (diagonal_injective U V 0)
  apply HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (diagonalMap U V) 0
  intro i hi
  change i+1=0 at hi
  exact Nat.succ_ne_zero i hi

theorem connecting_diagonal (p : ℕ) :
    connecting (F := F) U V p ≫ diagonalCohomology U V (p+1)=0 :=
  (shortComplex_shortExact (F := F) U V).δ_comp p (p+1) rfl

theorem difference_connecting (p : ℕ) :
    differenceCohomology (F := F) U V p ≫ connecting U V p=0 :=
  (shortComplex_shortExact (F := F) U V).comp_δ p (p+1) rfl

omit [FiniteDimensional ℝ E] in
theorem diagonal_difference (p : ℕ) :
    diagonalCohomology (F := F) U V p ≫ differenceCohomology U V p=0 := by
  change HomologicalComplex.homologyMap (shortComplex (F := F) U V).f p ≫
    HomologicalComplex.homologyMap (shortComplex (F := F) U V).g p=0
  rw [← HomologicalComplex.homologyMap_comp,(shortComplex (F := F) U V).zero,
    HomologicalComplex.homologyMap_zero]

theorem exact_at_intersection (p : ℕ) :
    (ShortComplex.mk _ _ (connecting_diagonal (F := F) U V p)).Exact :=
  (shortComplex_shortExact (F := F) U V).homology_exact₁ p (p+1) rfl

theorem exact_at_pair (p : ℕ) :
    (ShortComplex.mk _ _ (diagonal_difference (F := F) U V p)).Exact :=
  (shortComplex_shortExact (F := F) U V).homology_exact₂ p

theorem exact_at_union (p : ℕ) :
    (ShortComplex.mk _ _ (difference_connecting (F := F) U V p)).Exact :=
  (shortComplex_shortExact (F := F) U V).homology_exact₃ p (p+1) rfl

end ANNS.CompactFormInclusion
