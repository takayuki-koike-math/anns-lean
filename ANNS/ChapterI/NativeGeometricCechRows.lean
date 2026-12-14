module

public import ANNS.ChapterI.NativeGeometricCurrentRestriction
public import ANNS.ChapterI.BundleCurrentPresheaf

/-! # Exact Cech rows in every geometric current degree

The nonzero degrees are identified with genuine LF currents on compact
test forms. Degrees above the manifold dimension are actual zero objects.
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

def presheaf (q : ℕ) : LinearOpenPresheaf M where
  obj W := (complex A Γ hΓ n W).X q
  restriction V W h := restriction A Γ hΓ n V W h q
  restriction_refl V := restriction_refl A Γ hΓ n V q
  restriction_comp V W X hVW hWX := restriction_comp A Γ hΓ n V W X hVW hWX q

def presheafD (q : ℕ) : LinearOpenPresheaf.Hom (presheaf A Γ hΓ n q) (presheaf A Γ hΓ n (q+1)) where
  component W := d A Γ hΓ n W q
  natural V W h T := (restriction_d A Γ hΓ n V W h q T).symm

def presheafObjectIso (p q : ℕ) (h : p+q=n) :
    LinearOpenPresheaf.Iso (presheaf A Γ hΓ n q)
      (BundleOpenCurrent.presheaf (A.formCover (Fin p))) where
  component W := objectEquiv A Γ hΓ n W p q (by omega)
  natural V W hVW T := restrictionMap_object A Γ hΓ n V W hVW p q (by omega) T

variable {κ : Type*} (U : κ → Opens M) (P : ManifoldCoverPartition.Partition (E := E) U)

include P in
theorem presheaf_rows (q : ℕ) : (presheaf A Γ hΓ n q).RowsExact U := by
  by_cases hq : q≤n
  · exact (presheafObjectIso A Γ hΓ n (n-q) q (by omega)).rowsExact U
      (BundleOpenCurrent.presheaf_rows (A.formCover (Fin (n-q))) U P)
  · let : ∀ W,Subsingleton ((presheaf A Γ hΓ n q).obj W) :=
      fun W ↦ space_above A Γ hΓ n W q (by omega)
    exact LinearOpenPresheaf.rowsExact_of_subsingleton _ U

include P in
theorem presheaf_augmentationExact (q : ℕ) : (presheaf A Γ hΓ n q).AugmentationExact U := by
  by_cases hq : q≤n
  · exact (presheafObjectIso A Γ hΓ n (n-q) q (by omega)).augmentationExact U
      (BundleOpenCurrent.presheaf_augmentationExact (A.formCover (Fin (n-q))) U P)
  · let : ∀ W,Subsingleton ((presheaf A Γ hΓ n q).obj W) :=
      fun W ↦ space_above A Γ hΓ n W q (by omega)
    exact LinearOpenPresheaf.augmentationExact_of_subsingleton _ U

end ANNS.NativeGeometricCurrents
