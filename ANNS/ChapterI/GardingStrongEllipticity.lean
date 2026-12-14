module

public import ANNS.ChapterI.GardingMatrix
public import ANNS.ChapterI.EllipticGeometricDecomposition

/-! # ANNS I.8.36 — strong ellipticity of an even-order bundle operator

The real cotangent norm is the operator norm for the Riemannian tangent fiber. The proof will use only pointwise strict positivity.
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

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

open scoped Bundle
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)

    {m : ℕ} (Q : C.DifferentialOperator (2*m))

def PositivePrincipal : Prop :=
  ∀ (p : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) p →L[ℝ] ℝ),ξ ≠ 0 →
    ∀ v : B p,v ≠ 0 → 0 < (-1:ℝ)^m * ((g.form p).inner (C.realPrincipalSymbol Q p ξ v) v).re

def energyCoefficients (ρ : C.PositiveChartDensity) (j : C.Index) : Coefficients n r (2*m) :=
  leftProduct (C.metricBlock g ρ j) (Q.coefficients j)

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in

theorem energyCoefficients_smooth (hg : C.SmoothHermitian g) {ρ : C.PositiveChartDensity}
    (hρ : C.SmoothDensity ρ) (j : C.Index) (z a b) :
    ContDiffOn ℝ ∞ (fun y ↦ C.energyCoefficients g Q ρ j z y a b) (C.chart j).target :=
  leftProduct_smooth (C.metricBlock_smooth g ρ hg hρ j) (Q.smooth j) z a b

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in

theorem positivePrincipal_elliptic (h : C.PositivePrincipal g Q) : C.IsElliptic Q := by
  intro p ξ hξ
  obtain ⟨j,hj⟩ := C.covers p
  let e := (C.trivialization j).linearEquivAt ℂ p (C.source_subset j hj)
  let : FiniteDimensional ℂ (B p) := LinearEquiv.finiteDimensional e.symm
  have hi : Injective (C.realPrincipalSymbol Q p ξ) := by
    intro u v huv
    by_contra hn
    have hp := h p ξ hξ (u-v) (sub_ne_zero.mpr hn)
    have hz : ∀ w : B p,(g.form p).inner 0 w = 0 := by
      intro w
      let : InnerProductSpace.Core ℂ (B p) := g.form p
      exact InnerProductSpace.Core.inner_zero_left _
    simp only [map_sub,huv,sub_self,hz,Complex.zero_re,mul_zero,lt_self_iff_false] at hp
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

def IsStronglyElliptic : Prop :=
  ∃ c : ℝ,0 < c ∧ ∀ (p : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) p →L[ℝ] ℝ),ξ ≠ 0 →
    ∀ v : B p,v ≠ 0 → c * ‖ξ‖^(2*m) * g.metricNorm p v ^ 2 ≤
      (-1:ℝ)^m * ((g.form p).inner (C.realPrincipalSymbol Q p ξ v) v).re

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in

theorem stronglyElliptic_positive (h : C.IsStronglyElliptic g Q) : C.PositivePrincipal g Q := by
  obtain ⟨c,hc,hb⟩ := h
  intro p ξ hξ v hv
  have h₀ : 0 < ‖ξ‖ := by
    by_contra! hn
    apply hξ
    ext w
    exact norm_le_zero_iff.mp ((ξ.le_opNorm w).trans
      (mul_nonpos_of_nonpos_of_nonneg hn (norm_nonneg _)))
  exact lt_of_lt_of_le (mul_pos (mul_pos hc (pow_pos h₀ (2*m)))
    (pow_pos (g.metricNorm_pos p v hv) 2)) (hb p ξ hξ v hv)

end ANNS.SmoothBundle.CoordinateCover
