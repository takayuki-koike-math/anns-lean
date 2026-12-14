module

public import ANNS.ChapterI.NativeOpenCompactMayerVietoris
public import ANNS.ChapterI.BundleOpenSplitting
public import ANNS.ChapterI.NonnegativeCohomologyHomology
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Actual compact native flat-bundle Mayer-Vietoris connecting maps and exactness -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenCompact
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ)

local instance (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance


variable [SigmaCompactSpace M] (U V : Opens M)

def connecting (p : ℕ) : (complex A Γ hΓ (U ⊔ V)).homology p ⟶
    (complex A Γ hΓ (U ⊓ V)).homology (p+1) :=
  (shortComplex_shortExact A Γ hΓ U V).δ p (p+1) rfl

def diagonalCohomology (p : ℕ) : (complex A Γ hΓ (U ⊓ V)).homology p ⟶
    (pairComplex A Γ hΓ U V).homology p :=
  HomologicalComplex.homologyMap (diagonalMap A Γ hΓ U V) p

def sumCohomology (p : ℕ) : (pairComplex A Γ hΓ U V).homology p ⟶
    (complex A Γ hΓ (U ⊔ V)).homology p :=
  HomologicalComplex.homologyMap (sumMap A Γ hΓ U V) p

omit [SigmaCompactSpace M] in
theorem diagonal_zero_mono : Mono (diagonalCohomology A Γ hΓ U V 0) := by
  let : Mono ((diagonalMap A Γ hΓ U V).f 0) :=
    (ModuleCat.mono_iff_injective _).mpr (by
      intro f g h
      exact (A.formCover (Fin 0)).openInclusion_injective (U ⊓ V) U inf_le_left
        (congrArg Prod.fst h))
  apply HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (diagonalMap A Γ hΓ U V) 0
  intro i hi
  change i+1=0 at hi
  exact Nat.succ_ne_zero i hi

theorem connecting_naturality {U' V' : Opens M}
    (f : shortComplex A Γ hΓ U V ⟶ shortComplex A Γ hΓ U' V') (p : ℕ) :
    HomologicalComplex.homologyMap f.τ₃ p ≫ connecting A Γ hΓ U' V' p=
      connecting A Γ hΓ U V p ≫ HomologicalComplex.homologyMap f.τ₁ (p+1) :=
  (HomologicalComplex.HomologySequence.δ_naturality f (shortComplex_shortExact A Γ hΓ U V)
    (shortComplex_shortExact A Γ hΓ U' V') p (p+1) rfl).symm

theorem connecting_diagonal (p : ℕ) :
    connecting A Γ hΓ U V p ≫ diagonalCohomology A Γ hΓ U V (p+1)=0 :=
  (shortComplex_shortExact A Γ hΓ U V).δ_comp p (p+1) rfl

theorem sum_connecting (p : ℕ) :
    sumCohomology A Γ hΓ U V p ≫ connecting A Γ hΓ U V p=0 :=
  (shortComplex_shortExact A Γ hΓ U V).comp_δ p (p+1) rfl

omit [SigmaCompactSpace M] in
theorem diagonal_sum (p : ℕ) :
    diagonalCohomology A Γ hΓ U V p ≫ sumCohomology A Γ hΓ U V p=0 := by
  change HomologicalComplex.homologyMap (shortComplex A Γ hΓ U V).f p ≫
    HomologicalComplex.homologyMap (shortComplex A Γ hΓ U V).g p=0
  rw [← HomologicalComplex.homologyMap_comp,(shortComplex A Γ hΓ U V).zero,
    HomologicalComplex.homologyMap_zero]

theorem exact_at_intersection (p : ℕ) :
    (ShortComplex.mk _ _ (connecting_diagonal A Γ hΓ U V p)).Exact :=
  (shortComplex_shortExact A Γ hΓ U V).homology_exact₁ p (p+1) rfl

theorem exact_at_pair (p : ℕ) :
    (ShortComplex.mk _ _ (diagonal_sum A Γ hΓ U V p)).Exact :=
  (shortComplex_shortExact A Γ hΓ U V).homology_exact₂ p

theorem exact_at_union (p : ℕ) :
    (ShortComplex.mk _ _ (sum_connecting A Γ hΓ U V p)).Exact :=
  (shortComplex_shortExact A Γ hΓ U V).homology_exact₃ p (p+1) rfl

end ANNS.NativeOpenCompact
