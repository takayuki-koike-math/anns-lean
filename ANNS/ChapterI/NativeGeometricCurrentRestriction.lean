module

public import ANNS.ChapterI.NativeOpenGeometricCurrents
public import ANNS.ChapterI.IntegerCurrentMaps
public import ANNS.ChapterI.IntegerCochainNonnegative

/-! # Restriction of the actual geometric current complex on manifold opens

All integer degrees are retained, including the two zero ends. These are
actual continuous transposes of extension by zero on compact tests.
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

namespace ANNS.NativeGeometricCurrents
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
local instance (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance

abbrev complex (U : Opens M) := NativeOpenCurrents.geometricComplex A Γ hΓ U n
abbrev Space (U : Opens M) (q : ℕ) := IntegerCochain.Space (complex A Γ hΓ n U) q
def d (U : Opens M) := IntegerCochain.d (complex A Γ hΓ n U)

theorem d_square (U : Opens M) (q : ℕ) (T : Space A Γ hΓ n U q) :
    d A Γ hΓ n U (q+1) (d A Γ hΓ n U q T)=0 :=
  IntegerCochain.d_square (complex A Γ hΓ n U) q T

def restrictionMap (U V : Opens M) (h : U ≤ V) : complex A Γ hΓ n V ⟶ complex A Γ hΓ n U :=
  ContinuousDualComplex.integerMap (openTestD A Γ U) (openTestD A Γ V)
    (openTestD_comp A Γ hΓ U) (openTestD_comp A Γ hΓ V)
    (fun p ↦ (A.formCover (Fin p)).openInclusion U V h)
    (fun p f ↦ openTestD_inclusion A Γ U V h p f) n

def objectEquiv (U : Opens M) (p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q) :
    (complex A Γ hΓ n U).X q ≃ₗ[ℂ] NativeOpenCurrents.Current A U p :=
  ContinuousDualComplex.integerObjectEquivAt (openTestD A Γ U) (openTestD_comp A Γ hΓ U) n p q h

theorem restrictionMap_object (U V : Opens M) (h : U ≤ V) (p : ℕ) (q : ℤ)
    (hpq : (n : ℤ)-p=q) (T : (complex A Γ hΓ n V).X q) :
    objectEquiv A Γ hΓ n U p q hpq ((restrictionMap A Γ hΓ n U V h).f q T)=
      NativeOpenCurrents.restriction A U V h p (objectEquiv A Γ hΓ n V p q hpq T) :=
  ContinuousDualComplex.integerMap_object _ _ _ _ _ _ n p q hpq T

def restriction (U V : Opens M) (h : U ≤ V) (q : ℕ) :
    Space A Γ hΓ n V q →ₗ[ℂ] Space A Γ hΓ n U q :=
  IntegerCochain.map (restrictionMap A Γ hΓ n U V h) q

theorem restriction_d (U V : Opens M) (h : U ≤ V) (q : ℕ) (T : Space A Γ hΓ n V q) :
    restriction A Γ hΓ n U V h (q+1) (d A Γ hΓ n V q T)=
      d A Γ hΓ n U q (restriction A Γ hΓ n U V h q T) :=
  IntegerCochain.map_d (restrictionMap A Γ hΓ n U V h) q T

theorem space_above (U : Opens M) (q : ℕ) (hq : n<q) : Subsingleton (Space A Γ hΓ n U q) :=
  ContinuousDualComplex.integerObject_above _ _ n q (by exact_mod_cast hq)

theorem d_object (U : Opens M) (p q : ℕ) (h : p+q+1=n) (T : Space A Γ hΓ n U q) :
    objectEquiv A Γ hΓ n U p (q+1 : ℕ) (by omega) (d A Γ hΓ n U q T)=
      CurrentSigns.sign n p • NativeOpenCurrents.d A Γ U p
        (objectEquiv A Γ hΓ n U (p+1) q (by omega) T) := by
  exact (ContinuousDualComplex.integer_d_object (openTestD A Γ U) (openTestD_comp A Γ hΓ U)
    n p q (q+1 : ℕ) (by omega) (by omega) T).trans
      (ContinuousDualComplex.scaled_differential (openTestD A Γ U) (CurrentSigns.sign n) p _)

theorem restriction_refl (U : Opens M) (q : ℕ) (T : Space A Γ hΓ n U q) :
    restriction A Γ hΓ n U U le_rfl q T=T := by
  by_cases hq : q≤n
  · have h : (n : ℤ)-(n-q : ℕ)=q := by omega
    apply (objectEquiv A Γ hΓ n U (n-q) q h).injective
    exact restrictionMap_object A Γ hΓ n U U le_rfl (n-q) q h T
  · let := space_above A Γ hΓ n U q (by omega)
    exact Subsingleton.elim _ _

theorem restriction_comp (U V W : Opens M) (hUV : U ≤ V) (hVW : V ≤ W)
    (q : ℕ) (T : Space A Γ hΓ n W q) :
    restriction A Γ hΓ n U V hUV q (restriction A Γ hΓ n V W hVW q T)=
      restriction A Γ hΓ n U W (hUV.trans hVW) q T := by
  by_cases hq : q≤n
  · have h : (n : ℤ)-(n-q : ℕ)=q := by omega
    apply (objectEquiv A Γ hΓ n U (n-q) q h).injective
    change objectEquiv A Γ hΓ n U (n-q) q h
      ((restrictionMap A Γ hΓ n U V hUV).f q ((restrictionMap A Γ hΓ n V W hVW).f q T))=
      objectEquiv A Γ hΓ n U (n-q) q h ((restrictionMap A Γ hΓ n U W _).f q T)
    rw [restrictionMap_object,restrictionMap_object,restrictionMap_object]
    rfl
  · let := space_above A Γ hΓ n U q (by omega)
    exact Subsingleton.elim _ _

def homologyEquiv (U : Opens M) (q : ℕ) :
    NativeOpenCurrents.GeometricCohomology A Γ hΓ U (Module.finrank ℝ E) q ≃ₗ[ℂ]
      NonnegativeCohomology.Cohomology (d A Γ hΓ (Module.finrank ℝ E) U)
        (d_square A Γ hΓ (Module.finrank ℝ E) U) q := by
  let : Subsingleton ((complex A Γ hΓ (Module.finrank ℝ E) U).X (-1)) :=
    ContinuousDualComplex.integerObject_below (openTestD A Γ U) (openTestD_comp A Γ hΓ U)
    (Module.finrank ℝ E) (NativeOpenCurrents.openTests_subsingleton A U) (-1) (by norm_num)
  exact IntegerCochain.homologyEquiv (complex A Γ hΓ (Module.finrank ℝ E) U) q

end ANNS.NativeGeometricCurrents
