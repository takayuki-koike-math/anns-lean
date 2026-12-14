module

public import ANNS.ChapterI.NativeOpenCurrentComplex
public import ANNS.ChapterI.GeometricCurrentSigns
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import ANNS.ChapterI.BundleOpenCurrentMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Actual signed native current Mayer-Vietoris complexes

In fixed dimension n the target-test-degree sign is (-1)^(n-p), with an
integer exponent. These are actual signed transpose complexes and actual
mathlib connecting morphisms on arbitrary manifold opens. The exactness
uses the previously proved genuine LF restriction and splitting maps.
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

namespace ANNS.NativeOpenSignedCurrents
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ) (n : ℕ)

local instance (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

abbrev Current (U : Opens M) (p : ℕ) := StrongDual ℂ (OpenTests A U p)

def d (U : Opens M) (p : ℕ) : Current A U (p+1) →L[ℂ] Current A U p :=
  CurrentSigns.sign n p • NativeOpenCurrents.d A Γ U p

include hΓ in
theorem d_square (U : Opens M) (p : ℕ) (T : Current A U (p+2)) :
    d A Γ n U p (d A Γ n U (p+1) T)=0 := by
  change CurrentSigns.sign n p • NativeOpenCurrents.d A Γ U p
    (CurrentSigns.sign n (p+1) • NativeOpenCurrents.d A Γ U (p+1) T)=0
  rw [map_smul,NativeOpenCurrents.d_square A Γ hΓ]
  apply ContinuousLinearMap.ext
  intro η
  change CurrentSigns.sign n p*(CurrentSigns.sign n (p+1)*0)=0
  simp only [mul_zero]


def complex (U : Opens M) : ChainComplex (ModuleCat ℂ) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of ℂ (Current A U p))
    (fun p ↦ ModuleCat.ofHom (d A Γ n U p).toLinearMap) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact d_square A Γ hΓ n U p)

def restriction (U V : Opens M) (h : U ≤ V) (p : ℕ) : Current A V p →L[ℂ] Current A U p :=
  BundleOpenCurrent.restriction (A.formCover (Fin p)) U V h

theorem restriction_d (U V : Opens M) (h : U ≤ V) (p : ℕ) (T : Current A V (p+1)) :
    d A Γ n U p (restriction A U V h (p+1) T)=restriction A U V h p (d A Γ n V p T) := by
  change CurrentSigns.sign n p • NativeOpenCurrents.d A Γ U p
    (NativeOpenCurrents.restriction A U V h (p+1) T)=
      NativeOpenCurrents.restriction A U V h p
        (CurrentSigns.sign n p • NativeOpenCurrents.d A Γ V p T)
  rw [map_smul,NativeOpenCurrents.restriction_d]


def pairD (U V : Opens M) (p : ℕ) : (Current A U (p+1) × Current A V (p+1)) →L[ℂ]
    Current A U p × Current A V p := (d A Γ n U p).prodMap (d A Γ n V p)

def pairComplex (U V : Opens M) : ChainComplex (ModuleCat ℂ) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of ℂ (Current A U p × Current A V p))
    (fun p ↦ ModuleCat.ofHom (pairD A Γ n U V p).toLinearMap) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro T
      exact Prod.ext (d_square A Γ hΓ n U p T.1) (d_square A Γ hΓ n V p T.2))

def pairRestriction (U V : Opens M) (p : ℕ) : Current A (U ⊔ V) p →L[ℂ]
    Current A U p × Current A V p := BundleOpenCurrent.pairRestriction (A.formCover (Fin p)) U V

def difference (U V : Opens M) (p : ℕ) : (Current A U p × Current A V p) →L[ℂ]
    Current A (U ⊓ V) p := BundleOpenCurrent.difference (A.formCover (Fin p)) U V

theorem pairRestriction_d (U V : Opens M) (p : ℕ) (T : Current A (U ⊔ V) (p+1)) :
    pairD A Γ n U V p (pairRestriction A U V (p+1) T)=pairRestriction A U V p (d A Γ n (U ⊔ V) p T) :=
  Prod.ext (restriction_d A Γ n U (U ⊔ V) le_sup_left p T)
    (restriction_d A Γ n V (U ⊔ V) le_sup_right p T)

theorem difference_d (U V : Opens M) (p : ℕ) (T : Current A U (p+1) × Current A V (p+1)) :
    d A Γ n (U ⊓ V) p (difference A U V (p+1) T)=difference A U V p (pairD A Γ n U V p T) := by
  change d A Γ n (U ⊓ V) p (restriction A (U ⊓ V) U inf_le_left (p+1) T.1-
    restriction A (U ⊓ V) V inf_le_right (p+1) T.2)=_
  rw [map_sub,restriction_d,restriction_d]
  rfl

def restrictionMap (U V : Opens M) : complex A Γ hΓ n (U ⊔ V) ⟶ pairComplex A Γ hΓ n U V :=
  ChainComplex.ofHom (fun p ↦ ModuleCat.ofHom (pairRestriction A U V p).toLinearMap) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact pairRestriction_d A Γ n U V p)

def differenceMap (U V : Opens M) : pairComplex A Γ hΓ n U V ⟶ complex A Γ hΓ n (U ⊓ V) :=
  ChainComplex.ofHom (fun p ↦ ModuleCat.ofHom (difference A U V p).toLinearMap) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact difference_d A Γ n U V p)

def shortComplex (U V : Opens M) : ShortComplex (ChainComplex (ModuleCat ℂ) ℕ) :=
  ShortComplex.mk (restrictionMap A Γ hΓ n U V) (differenceMap A Γ hΓ n U V) (by
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact BundleOpenCurrent.difference_pairRestriction (A.formCover (Fin p)) U V)

variable [SigmaCompactSpace M]

theorem shortComplex_shortExact (U V : Opens M) : (shortComplex A Γ hΓ n U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro p
  obtain ⟨hi,he,hs⟩ := BundleOpenCurrent.short_exact (A.formCover (Fin p)) U V
  refine { exact := ?_,mono_f := ?_,epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro T hT
    exact (show T ∈ (pairRestriction A U V p).range from he.symm ▸ hT)
  · exact (ModuleCat.mono_iff_injective _).mpr hi
  · exact (ModuleCat.epi_iff_surjective _).mpr hs


def connecting (U V : Opens M) (p : ℕ) : (complex A Γ hΓ n (U ⊓ V)).homology (p+1) ⟶
    (complex A Γ hΓ n (U ⊔ V)).homology p :=
  (shortComplex_shortExact A Γ hΓ n U V).δ (p+1) p rfl

def cycles (U : Opens M) : (p : ℕ) → Submodule ℂ (Current A U p)
  | 0 => ⊤
  | p+1 => (d A Γ n U p).ker

instance (U : Opens M) (p : ℕ) : AddCommGroup (cycles A Γ n U p) := (cycles A Γ n U p).addCommGroup
instance (U : Opens M) (p : ℕ) : Module ℂ (cycles A Γ n U p) := (cycles A Γ n U p).module

omit [SigmaCompactSpace M] in
theorem cycle_next_zero (U : Opens M) (p : ℕ) (a : cycles A Γ n U p) :
    (forget₂ (ModuleCat ℂ) Ab).map
      ((complex A Γ hΓ n U).d p ((ComplexShape.down ℕ).next p)) a.val=0 := by
  cases p with
  | zero => simp [complex]
  | succ p =>
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (p+1) p from rfl)]
    simp only [complex,ChainComplex.of_d]
    exact a.property

def homologyClass (U : Opens M) (p : ℕ) (a : cycles A Γ n U p) : (complex A Γ hΓ n U).homology p :=
  ((complex A Γ hΓ n U).homologyπ p).hom ((complex A Γ hΓ n U).cyclesMk a.val
    ((ComplexShape.down ℕ).next p) rfl (cycle_next_zero A Γ hΓ n U p a))

variable (U V : Opens M)

include hΓ in
theorem connecting_cycle (p : ℕ)
    (b : Current A U (p+1) × Current A V (p+1)) (z : Current A (U ⊔ V) p)
    (hz : pairRestriction A U V p z=pairD A Γ n U V p b) : z ∈ cycles A Γ n (U ⊔ V) p := by
  cases p with
  | zero => trivial
  | succ p =>
    change d A Γ n (U ⊔ V) p z=0
    apply (BundleOpenCurrent.short_exact (A.formCover (Fin p)) U V).1
    rw [map_zero]
    change pairRestriction A U V p (d A Γ n (U ⊔ V) p z)=0
    rw [← pairRestriction_d,hz]
    exact Prod.ext (d_square A Γ hΓ n U p b.1) (d_square A Γ hΓ n V p b.2)

theorem connecting_homologyClass (p : ℕ) (a : cycles A Γ n (U ⊓ V) (p+1))
    (b : Current A U (p+1) × Current A V (p+1)) (z : cycles A Γ n (U ⊔ V) p)
    (hb : difference A U V (p+1) b=a.val) (hz : pairRestriction A U V p z.val=pairD A Γ n U V p b) :
    (connecting A Γ hΓ n U V p).hom (homologyClass A Γ hΓ n (U ⊓ V) (p+1) a)=
      homologyClass A Γ hΓ n (U ⊔ V) p z := by
  have hx : (forget₂ (ModuleCat ℂ) Ab).map
      ((complex A Γ hΓ n (U ⊓ V)).d (p+1) p) a.val=0 := by
    simp only [complex,ChainComplex.of_d]
    exact a.property
  have hb' : (forget₂ (ModuleCat ℂ) Ab).map
      ((shortComplex A Γ hΓ n U V).g.f (p+1)) b=a.val := hb
  have hz' : (forget₂ (ModuleCat ℂ) Ab).map
      ((shortComplex A Γ hΓ n U V).f.f p) z.val=
        (forget₂ (ModuleCat ℂ) Ab).map ((pairComplex A Γ hΓ n U V).d (p+1) p) b := by
    simp only [pairComplex,ChainComplex.of_d]
    exact hz
  exact (shortComplex_shortExact A Γ hΓ n U V).δ_apply (p+1) p rfl a.val hx b hb' z.val hz'
    ((ComplexShape.down ℕ).next p) rfl


def restrictionHomology (p : ℕ) : (complex A Γ hΓ n (U ⊔ V)).homology p ⟶
    (pairComplex A Γ hΓ n U V).homology p :=
  HomologicalComplex.homologyMap (restrictionMap A Γ hΓ n U V) p

def differenceHomology (p : ℕ) : (pairComplex A Γ hΓ n U V).homology p ⟶
    (complex A Γ hΓ n (U ⊓ V)).homology p :=
  HomologicalComplex.homologyMap (differenceMap A Γ hΓ n U V) p

theorem connecting_restriction (p : ℕ) :
    connecting A Γ hΓ n U V p ≫ restrictionHomology A Γ hΓ n U V p=0 :=
  (shortComplex_shortExact A Γ hΓ n U V).δ_comp (p+1) p rfl

theorem difference_connecting (p : ℕ) :
    differenceHomology A Γ hΓ n U V (p+1) ≫ connecting A Γ hΓ n U V p=0 :=
  (shortComplex_shortExact A Γ hΓ n U V).comp_δ (p+1) p rfl

omit [SigmaCompactSpace M] in
theorem restriction_difference (p : ℕ) :
    restrictionHomology A Γ hΓ n U V p ≫ differenceHomology A Γ hΓ n U V p=0 := by
  change HomologicalComplex.homologyMap (shortComplex A Γ hΓ n U V).f p ≫
    HomologicalComplex.homologyMap (shortComplex A Γ hΓ n U V).g p=0
  rw [← HomologicalComplex.homologyMap_comp,(shortComplex A Γ hΓ n U V).zero,
    HomologicalComplex.homologyMap_zero]

theorem exact_at_union (p : ℕ) :
    (ShortComplex.mk _ _ (connecting_restriction A Γ hΓ n U V p)).Exact :=
  (shortComplex_shortExact A Γ hΓ n U V).homology_exact₁ (p+1) p rfl

theorem exact_at_pair (p : ℕ) :
    (ShortComplex.mk _ _ (restriction_difference A Γ hΓ n U V p)).Exact :=
  (shortComplex_shortExact A Γ hΓ n U V).homology_exact₂ p

theorem exact_at_intersection (p : ℕ) :
    (ShortComplex.mk _ _ (difference_connecting A Γ hΓ n U V p)).Exact :=
  (shortComplex_shortExact A Γ hΓ n U V).homology_exact₃ (p+1) p rfl

theorem connecting_naturality {U' V' : Opens M}
    (f : shortComplex A Γ hΓ n U V ⟶ shortComplex A Γ hΓ n U' V') (p : ℕ) :
    HomologicalComplex.homologyMap f.τ₃ (p+1) ≫ connecting A Γ hΓ n U' V' p=
      connecting A Γ hΓ n U V p ≫ HomologicalComplex.homologyMap f.τ₁ p :=
  (HomologicalComplex.HomologySequence.δ_naturality f (shortComplex_shortExact A Γ hΓ n U V)
    (shortComplex_shortExact A Γ hΓ n U' V') (p+1) p rfl).symm


end ANNS.NativeOpenSignedCurrents
