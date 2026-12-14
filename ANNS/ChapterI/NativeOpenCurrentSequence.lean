module

public import ANNS.ChapterI.NativeOpenCurrentComplex
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! # I.8.53: the native flat-current Mayer-Vietoris long exact sequence

These are mathlib connecting morphisms for the proved short exact sequence
of actual LF current spaces. The connecting map lowers the test degree.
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

namespace ANNS.NativeOpenCurrents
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

def connecting (p : ℕ) : (complex A Γ hΓ (U ⊓ V)).homology (p+1) ⟶
    (complex A Γ hΓ (U ⊔ V)).homology p :=
  (shortComplex_shortExact A Γ hΓ U V).δ (p+1) p rfl

def restrictionHomology (p : ℕ) : (complex A Γ hΓ (U ⊔ V)).homology p ⟶
    (pairComplex A Γ hΓ U V).homology p :=
  HomologicalComplex.homologyMap (restrictionMap A Γ hΓ U V) p

def differenceHomology (p : ℕ) : (pairComplex A Γ hΓ U V).homology p ⟶
    (complex A Γ hΓ (U ⊓ V)).homology p :=
  HomologicalComplex.homologyMap (differenceMap A Γ hΓ U V) p

theorem connecting_restriction (p : ℕ) :
    connecting A Γ hΓ U V p ≫ restrictionHomology A Γ hΓ U V p=0 :=
  (shortComplex_shortExact A Γ hΓ U V).δ_comp (p+1) p rfl

theorem difference_connecting (p : ℕ) :
    differenceHomology A Γ hΓ U V (p+1) ≫ connecting A Γ hΓ U V p=0 :=
  (shortComplex_shortExact A Γ hΓ U V).comp_δ (p+1) p rfl

omit [SigmaCompactSpace M] in
theorem restriction_difference (p : ℕ) :
    restrictionHomology A Γ hΓ U V p ≫ differenceHomology A Γ hΓ U V p=0 := by
  change HomologicalComplex.homologyMap (shortComplex A Γ hΓ U V).f p ≫
    HomologicalComplex.homologyMap (shortComplex A Γ hΓ U V).g p=0
  rw [← HomologicalComplex.homologyMap_comp,(shortComplex A Γ hΓ U V).zero,
    HomologicalComplex.homologyMap_zero]

theorem exact_at_union (p : ℕ) :
    (ShortComplex.mk _ _ (connecting_restriction A Γ hΓ U V p)).Exact :=
  (shortComplex_shortExact A Γ hΓ U V).homology_exact₁ (p+1) p rfl

theorem exact_at_pair (p : ℕ) :
    (ShortComplex.mk _ _ (restriction_difference A Γ hΓ U V p)).Exact :=
  (shortComplex_shortExact A Γ hΓ U V).homology_exact₂ p

theorem exact_at_intersection (p : ℕ) :
    (ShortComplex.mk _ _ (difference_connecting A Γ hΓ U V p)).Exact :=
  (shortComplex_shortExact A Γ hΓ U V).homology_exact₃ (p+1) p rfl

theorem connecting_naturality {U' V' : Opens M}
    (f : shortComplex A Γ hΓ U V ⟶ shortComplex A Γ hΓ U' V') (p : ℕ) :
    HomologicalComplex.homologyMap f.τ₃ (p+1) ≫ connecting A Γ hΓ U' V' p=
      connecting A Γ hΓ U V p ≫ HomologicalComplex.homologyMap f.τ₁ p :=
  (HomologicalComplex.HomologySequence.δ_naturality f (shortComplex_shortExact A Γ hΓ U V)
    (shortComplex_shortExact A Γ hΓ U' V') (p+1) p rfl).symm

end ANNS.NativeOpenCurrents
