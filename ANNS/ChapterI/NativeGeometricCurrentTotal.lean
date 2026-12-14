module

public import ANNS.ChapterI.NativeGeometricCechRows
public import ANNS.ChapterI.LinearOpenComplexTotal

/-! # Actual global flat currents and their Cech total complex

This comparison holds on arbitrary open covers of general manifolds, with
nontrivial flat coefficients. Only the usual smooth partition hypotheses
are used; every row-exactness and gluing assertion has already been proved.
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
    {κ : Type*} (U : κ → Opens M)

def signedDiagram : FirstQuadrant.Diagram (fun p q ↦ (presheaf A Γ hΓ n q).Cochain U p) :=
  LinearOpenComplex.signedDiagram (presheaf A Γ hΓ n) (presheafD A Γ hΓ n)
    (fun q W T ↦ d_square A Γ hΓ n W q T) U

variable [SigmaCompactSpace M]

theorem signedDiagram_rows : (signedDiagram A Γ hΓ n U).transpose.ColumnsExact :=
  LinearOpenComplex.signedDiagram_rows _ _ _ U
    (presheaf_rows A Γ hΓ n U (ManifoldCoverPartition.partition (E := E) U))

def nonnegativeTotalEquiv (q : ℕ) :
    NonnegativeCohomology.Cohomology (d A Γ hΓ n (NativeCechForms.ambient U))
      (d_square A Γ hΓ n (NativeCechForms.ambient U)) q ≃ₗ[ℂ]
        (signedDiagram A Γ hΓ n U).total.Cohomology (signedDiagram A Γ hΓ n U).d_square q :=
  LinearOpenComplex.globalTotalEquiv (presheaf A Γ hΓ n) (presheafD A Γ hΓ n)
    (fun q W T ↦ d_square A Γ hΓ n W q T) U
    (presheaf_augmentationExact A Γ hΓ n U (ManifoldCoverPartition.partition (E := E) U))
    (presheaf_rows A Γ hΓ n U (ManifoldCoverPartition.partition (E := E) U)) q

def geometricTotalEquiv (q : ℕ) :
    NativeOpenCurrents.GeometricCohomology A Γ hΓ (NativeCechForms.ambient U)
      (Module.finrank ℝ E) q ≃ₗ[ℂ]
        (signedDiagram A Γ hΓ (Module.finrank ℝ E) U).total.Cohomology
          (signedDiagram A Γ hΓ (Module.finrank ℝ E) U).d_square q :=
  (homologyEquiv A Γ hΓ (NativeCechForms.ambient U) q).trans
    (nonnegativeTotalEquiv A Γ hΓ (Module.finrank ℝ E) U q)

end ANNS.NativeGeometricCurrents
