module

public import ANNS.ChapterI.HodgeHarmonic
public import ANNS.ChapterI.ContinuationGlobal

/-! # ANNS I.8.65 — unique continuation for the Hodge Laplacian
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials BundleConnection SmoothBundle.CoordinateCover

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    {p q t m l : ℕ}

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex

attribute [local instance] altGroup

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
attribute [local instance] altNorm altComplex
variable [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable {A} (G : Geometry A)
variable [T2Space M] (Γ : Atlas A)

private theorem positive_norm_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] ℝ) (h : a ≠ 0) : 0 < ‖a‖^2 :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)

theorem laplacian_negative (p : ℕ) :
    (A.formCover (Fin p)).NegativeScalarSymbol (laplacian G Γ p).toPDE := by
  intro x ξ hξ
  refine ⟨‖ξ‖^2,positive_norm_sq ξ hξ,fun v ↦ ?_⟩
  rw [laplacian_symbol,← Complex.coe_smul]

variable [PreconnectedSpace M]

theorem harmonic_unique {s t : Forms A p} (hs : (laplacian G Γ p).map s = 0)
    (ht : (laplacian G Γ p).map t = 0) {U : Set M} (ho : IsOpen U) (hn : U.Nonempty)
    (h : ∀ x ∈ U,(A.formCover (Fin p)).glue s x = (A.formCover (Fin p)).glue t x) :
    s = t :=
  (A.formCover (Fin p)).unique_of_eq_on_open (laplacian G Γ p).toPDE
    (laplacian_negative G Γ p) (hs.trans ht.symm) ho hn h

end ANNS.Hodge
