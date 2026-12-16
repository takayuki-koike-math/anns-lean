module

public import ANNS.ChapterII.LocalDRDualMap

/-! # ANNS II.3.65, II.3.73. Restriction identifies the full continuous dual with the supported terms in every degree. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open Bundle
open scoped ContDiff Manifold

namespace DualComplex
open BundleConnection NativeGeometricCurrents FlatBundleCurrents

variable {E : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type} [∀ x,NormedAddCommGroup (B x)]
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
local instance : ∀ p,AddCommGroup (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,TopologicalSpace (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,ContinuousConstSMul ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance

variable [SigmaCompactSpace M]

abbrev R (q : ℕ) := IntegerCochain.map (restrictMap A Γ hΓ n) q

theorem range (q : ℕ) (w : Weights E (presheaf A Γ hΓ n q)) :
    Function.Injective (R A Γ hΓ n q) ∧ LinearMap.range (R A Γ hΓ n q) = w.compact := by
  by_cases hq : q ≤ n
  · let p := n-q
    have h : p+q=n := Nat.sub_add_cancel hq
    let e := presheafObjectIso A Γ hΓ n p q h
    let C := A.formCover (Fin p)
    have he : (n : ℤ)-p=q := by omega
    exact w.identify (OpenCurrents.weights C) e _
      ((toDual A Γ hΓ n p q he).trans (OpenCurrents.dualEquiv C))
      (fun T ↦ restrictMap_object A Γ hΓ n p q he T)
  · let : Subsingleton ((compactGeometricComplex A Γ hΓ n).X q) := above A Γ hΓ n q (by omega)
    let : Subsingleton ((presheaf A Γ hΓ n q).obj ⊤) := space_above A Γ hΓ n ⊤ q (by omega)
    exact w.identify_above _

def term (q : ℕ) (w : Weights E (presheaf A Γ hΓ n q)) :
    (compactGeometricComplex A Γ hΓ n).X q ≃ₗ[ℂ] w.compact :=
  w.ofRange (R A Γ hΓ n q) (range A Γ hΓ n q w)

theorem term_val (q : ℕ) (w : Weights E (presheaf A Γ hΓ n q))
    (T : (compactGeometricComplex A Γ hΓ n).X q) :
    (term A Γ hΓ n q w T).val = R A Γ hΓ n q T := rfl

end DualComplex

end ANNS.ChapterII.LocalDeRham
