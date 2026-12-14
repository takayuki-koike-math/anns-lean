module

public import ANNS.ChapterI.GardingSummation

/-! # ANNS I.8.36 — Gårding's inequality on compact manifolds

The proof uses actual integrated energies for arbitrary rank, variable coefficients and positive even order. The possibly nonsymmetric lower-order terms require no sign.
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

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [CompactSpace M]

theorem garding_partition_estimate (hm : 0 < m) (h : C.PositivePrincipal g Q)
    (hg : C.SmoothHermitian g) (ρ : C.PositiveChartDensity) (hρ : C.SmoothDensity ρ) :
    ∃ R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source),
      ∃ c : ℝ,0 < c ∧ ∃ D : ℝ,0 < D ∧ ∀ s : C.compatible,
        c * ‖C.sobolevInclusion P m s‖^2 ≤
          (C.sobolevMetricInner R g ρ (Q.map s) s).re + D * ‖C.metricInclusion P g ρ s‖^2 := by
  obtain ⟨R,hR⟩ := C.garding_concentration P g Q hm h hg ρ hρ
  have hl : m-1 < m := by omega
  let T := (C.sobolevToMetric P g ρ).comp (C.sobolevToL2 P (m-1))
  have ht : Injective T :=
    (C.metricToSobolev_right_inverse P g ρ).leftInverse.injective.comp
      (C.sobolevToL2_injective P _)
  let E := fun s ↦ (C.sobolevMetricInner R g ρ (Q.map s) s).re
  have hE (s : C.compatible) (t : ℝ) : E ((t:ℂ) • s) = t^2 * E s := by
    simp only [E,← metricInclusion_inner,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,Complex.re_ofReal_mul]
    ring
  obtain ⟨c,hc,D,hD,hb⟩ := EllipticEstimate.coercivity _ _ T E
    (C.sobolevInclusion_injective P m) (C.sobolevLower_compact P hl) ht hE hR
  refine ⟨R,c,hc,D,hD,fun s ↦ ?_⟩
  simpa only [E,T,ContinuousLinearMap.comp_apply,sobolevLower_inclusion,
    sobolevToL2_inclusion,sobolevToMetric_inclusion] using hb s

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable [MeasurableSpace M] [BorelSpace M]

theorem garding_of_positive (hm : 0 < m) (h : C.PositivePrincipal g Q)
    (hg : C.SmoothHermitian g) :
    ∃ c : ℝ,0 < c ∧ ∃ D : ℝ,0 < D ∧ ∀ s : C.compatible,
      c * ‖C.sobolevInclusion P m s‖^2 ≤
        (∫ p,C.pointPair g (Q.map s) s p ∂C.riemannianVolume P).re +
          D * ‖C.metricInclusion P g C.canonicalDensity s‖^2 := by
  obtain ⟨R,c,hc,D,hD,hb⟩ := C.garding_partition_estimate P g Q hm h hg
    C.canonicalDensity C.canonicalDensity_smooth
  refine ⟨c,hc,D,hD,fun s ↦ ?_⟩
  have ht := hb s
  rw [C.metricInner_riemannian,C.riemannianVolume_eq R (C.riemannianVolume_spec P)] at ht
  exact ht

/-- ANNS I.8.36, for the uniform symbol bound in the statement of the book. -/
theorem garding (hm : 0 < m) (h : C.IsStronglyElliptic g Q) (hg : C.SmoothHermitian g) :
    ∃ c : ℝ,0 < c ∧ ∃ D : ℝ,0 < D ∧ ∀ s : C.compatible,
      c * ‖C.sobolevInclusion P m s‖^2 ≤
        (∫ p,C.pointPair g (Q.map s) s p ∂C.riemannianVolume P).re +
          D * ‖C.metricInclusion P g C.canonicalDensity s‖^2 :=
  C.garding_of_positive P g Q hm (C.stronglyElliptic_positive g Q h) hg

end ANNS.SmoothBundle.CoordinateCover
