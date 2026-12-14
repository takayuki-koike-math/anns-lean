module

public import ANNS.ChapterI.HodgePositivity
public import ANNS.ChapterI.HodgeTestForms

/-! # ANNS I.8.63 — maximal realizations by duality with smooth tests

The weak equation is the Hilbert pairing against every smooth compactly supported form. Completeness has not yet been used.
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
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n μ)
variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

abbrev Geometry.L2 (μ : Measure M) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (p : ℕ) :=
  (A.formCover (Fin p)).TestL2 (G.metric p) μ

abbrev Geometry.embed (μ : Measure M) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (p : ℕ) : Tests A p →ₗ[ℂ] G.L2 μ p :=
  (A.formCover (Fin p)).testInclusion (G.metric p) μ

omit [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] in
theorem Geometry.dense (μ : Measure M) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (p : ℕ) :
    DenseRange (G.embed μ p) :=
  (A.formCover (Fin p)).testInclusion_dense (G.metric p) μ

omit [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] in
theorem Geometry.embed_inner (μ : Measure M) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (x y : Tests A p) :
    inner ℂ (G.embed μ p x) (G.embed μ p y) = G.pair μ x.val y.val :=
  (A.formCover (Fin p)).testInclusion_inner (G.metric p) μ x y

def differential (hμ : IsRiemannianVolume n μ) (p : ℕ) :
    GraphCore.Pair (Tests A p) (Tests A (p+1)) (G.L2 μ p) (G.L2 μ (p+1)) where
  j := G.embed μ p
  k := G.embed μ (p+1)
  a := (derivative A Γ p).tests
  b := (delta G Γ p).tests
  ibp x y := by
    rw [G.embed_inner,G.embed_inner,← G.pair_swap μ y.val,← G.pair_swap μ _ x.val]
    exact congrArg conj (paired_dagger G hμ (derivative A Γ p) y.val x.val
      (.inr (testOn_univ.mpr x.property)))

def zeroPair (μ : Measure M) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    GraphCore.Pair (Tests A 0) (Tests A 0) (G.L2 μ 0) (G.L2 μ 0) where
  j := G.embed μ 0
  k := G.embed μ 0
  a := 0
  b := 0
  ibp x y := by simp

end ANNS.Hodge
