module

public import ANNS.ChapterI.HodgeLocalTranspose
public import ANNS.ChapterI.EllipticPairSeparation

/-! # The integrated Hermitian form on arbitrary-degree smooth bundle forms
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
variable {A} (G : Geometry A)

namespace Geometry
variable [MeasurableSpace M] (μ : Measure M)

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem pair_swap (s t : Forms A p) : conj (G.pair μ s t) = G.pair μ t s :=
  (A.formCover (Fin p)).paired_swap (G.metric p) μ s t

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem pair_zero (s : Forms A p) : G.pair μ 0 s = 0 :=
  (A.formCover (Fin p)).paired_zero (G.metric p) μ s

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem pair_zero_right (s : Forms A p) : G.pair μ s 0 = 0 := by
  rw [← G.pair_swap,G.pair_zero,map_zero]

variable [T2Space M] [BorelSpace M] [IsLocallyFiniteMeasure μ]
    {s t f : Forms A p}

theorem pair_add
    (h : (A.formCover (Fin p)).TestOn univ s ∨ (A.formCover (Fin p)).TestOn univ f)
    (k : (A.formCover (Fin p)).TestOn univ t ∨ (A.formCover (Fin p)).TestOn univ f) :
    G.pair μ (s+t) f = G.pair μ s f + G.pair μ t f :=
  (A.formCover (Fin p)).paired_add (G.metric p) μ h k

theorem pair_add_right
    (h : (A.formCover (Fin p)).TestOn univ s ∨ (A.formCover (Fin p)).TestOn univ f)
    (k : (A.formCover (Fin p)).TestOn univ t ∨ (A.formCover (Fin p)).TestOn univ f) :
    G.pair μ f (s+t) = G.pair μ f s + G.pair μ f t :=
  (A.formCover (Fin p)).paired_add_right (G.metric p) μ h k

theorem pair_nonneg (h : (A.formCover (Fin p)).TestOn univ s) :
    0 ≤ (G.pair μ s s).re := (A.formCover (Fin p)).paired_nonneg (G.metric p) μ h

theorem pair_pos [μ.IsOpenPosMeasure] (h : (A.formCover (Fin p)).TestOn univ s) :
    (G.pair μ s s).re = 0 ↔ s = 0 :=
  (A.formCover (Fin p)).paired_self_zero (G.metric p) μ h

end Geometry

end ANNS.Hodge
