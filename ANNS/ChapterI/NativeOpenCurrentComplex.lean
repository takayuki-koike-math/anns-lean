module

public import ANNS.ChapterI.BundleOpenConnection
public import ANNS.ChapterI.BundleOpenCurrentMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # I.8.53: actual native flat-current complexes and restriction maps

The index is the test degree, so transposition gives a chain differential.
The genuine bundle connection supplies every differential. Its square-zero
identity and restriction compatibility are proved on the actual LF tests.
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

abbrev Current (U : Opens M) (p : ℕ) := StrongDual ℂ (OpenTests A U p)

def d (U : Opens M) (p : ℕ) : Current A U (p+1) →L[ℂ] Current A U p :=
  Distribution.extend (openTestD A Γ U p)

include hΓ in
theorem d_square (U : Opens M) (p : ℕ) (T : Current A U (p+2)) :
    d A Γ U p (d A Γ U (p+1) T)=0 := by
  apply ContinuousLinearMap.ext
  intro f
  change T (openTestD A Γ U (p+1) (openTestD A Γ U p f))=0
  rw [openTestD_square A Γ hΓ,map_zero]

def complex (U : Opens M) : ChainComplex (ModuleCat ℂ) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of ℂ (Current A U p))
    (fun p ↦ ModuleCat.ofHom (d A Γ U p).toLinearMap) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact d_square A Γ hΓ U p)

def restriction (U V : Opens M) (h : U ≤ V) (p : ℕ) : Current A V p →L[ℂ] Current A U p :=
  BundleOpenCurrent.restriction (A.formCover (Fin p)) U V h

theorem restriction_d (U V : Opens M) (h : U ≤ V) (p : ℕ) (T : Current A V (p+1)) :
    d A Γ U p (restriction A U V h (p+1) T)=restriction A U V h p (d A Γ V p T) := by
  apply ContinuousLinearMap.ext
  intro f
  exact congrArg T (openTestD_inclusion A Γ U V h p f).symm

def pairD (U V : Opens M) (p : ℕ) : (Current A U (p+1) × Current A V (p+1)) →L[ℂ]
    Current A U p × Current A V p := (d A Γ U p).prodMap (d A Γ V p)

def pairComplex (U V : Opens M) : ChainComplex (ModuleCat ℂ) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of ℂ (Current A U p × Current A V p))
    (fun p ↦ ModuleCat.ofHom (pairD A Γ U V p).toLinearMap) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro T
      exact Prod.ext (d_square A Γ hΓ U p T.1) (d_square A Γ hΓ V p T.2))

def pairRestriction (U V : Opens M) (p : ℕ) : Current A (U ⊔ V) p →L[ℂ]
    Current A U p × Current A V p := BundleOpenCurrent.pairRestriction (A.formCover (Fin p)) U V

def difference (U V : Opens M) (p : ℕ) : (Current A U p × Current A V p) →L[ℂ]
    Current A (U ⊓ V) p := BundleOpenCurrent.difference (A.formCover (Fin p)) U V

theorem pairRestriction_d (U V : Opens M) (p : ℕ) (T : Current A (U ⊔ V) (p+1)) :
    pairD A Γ U V p (pairRestriction A U V (p+1) T)=pairRestriction A U V p (d A Γ (U ⊔ V) p T) :=
  Prod.ext (restriction_d A Γ U (U ⊔ V) le_sup_left p T)
    (restriction_d A Γ V (U ⊔ V) le_sup_right p T)

theorem difference_d (U V : Opens M) (p : ℕ) (T : Current A U (p+1) × Current A V (p+1)) :
    d A Γ (U ⊓ V) p (difference A U V (p+1) T)=difference A U V p (pairD A Γ U V p T) := by
  change d A Γ (U ⊓ V) p (restriction A (U ⊓ V) U inf_le_left (p+1) T.1-
    restriction A (U ⊓ V) V inf_le_right (p+1) T.2)=_
  rw [map_sub,restriction_d,restriction_d]
  rfl

def restrictionMap (U V : Opens M) : complex A Γ hΓ (U ⊔ V) ⟶ pairComplex A Γ hΓ U V :=
  ChainComplex.ofHom (fun p ↦ ModuleCat.ofHom (pairRestriction A U V p).toLinearMap) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact pairRestriction_d A Γ U V p)

def differenceMap (U V : Opens M) : pairComplex A Γ hΓ U V ⟶ complex A Γ hΓ (U ⊓ V) :=
  ChainComplex.ofHom (fun p ↦ ModuleCat.ofHom (difference A U V p).toLinearMap) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact difference_d A Γ U V p)

def shortComplex (U V : Opens M) : ShortComplex (ChainComplex (ModuleCat ℂ) ℕ) :=
  ShortComplex.mk (restrictionMap A Γ hΓ U V) (differenceMap A Γ hΓ U V) (by
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact BundleOpenCurrent.difference_pairRestriction (A.formCover (Fin p)) U V)

variable [SigmaCompactSpace M]

theorem shortComplex_shortExact (U V : Opens M) : (shortComplex A Γ hΓ U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro p
  obtain ⟨hi,he,hs⟩ := BundleOpenCurrent.short_exact (A.formCover (Fin p)) U V
  refine { exact := ?_,mono_f := ?_,epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro T hT
    exact (show T ∈ (pairRestriction A U V p).range from he.symm ▸ hT)
  · exact (ModuleCat.mono_iff_injective _).mpr hi
  · exact (ModuleCat.epi_iff_surjective _).mpr hs

end ANNS.NativeOpenCurrents
