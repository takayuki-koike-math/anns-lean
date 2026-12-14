module

public import ANNS.ChapterI.GardingStrongEllipticity

/-! # Strict positivity in a Riemannian frame gives the real-frequency sign used by Plancherel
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

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

theorem strongAt_chart (h : C.PositivePrincipal g Q) (ρ : C.PositiveChartDensity)
    (j : C.Index) {y : Chart n} (hy : y ∈ (C.chart j).target) :
    StrongAt (C.energyCoefficients g Q ρ j) y := by
  intro u hu v hv
  obtain ⟨ξ,hξ,he⟩ := C.covector_tuple j hy u hu
  let p := (C.chart j).symm y
  let L := (C.trivialization j).symmₗ ℂ p
  have hx := (C.chart j).map_target hy
  have hb := C.source_subset j hx
  have hv' : L v ≠ 0 := by
    intro hz
    have hh := congrArg ((C.trivialization j).linearMapAt ℂ p) hz
    apply hv
    simpa only [L,p,(C.trivialization j).linearMapAt_symmₗ hb,map_zero] using hh
  have hp := h p ξ hξ (L v) hv'
  have hid : C.realPrincipalSymbol Q p ξ (L v) =
      L (symbol (Q.coefficients j) y (realCovector u) v) := by
    rw [realPrincipalSymbol,C.principalSymbol_eq Q j hx]
    simp only [coordinateSymbol,LinearMap.comp_apply,L,p,(C.trivialization j).linearMapAt_symmₗ hb,
      he,(C.chart j).right_inv hy]
  rw [hid] at hp
  rw [energyCoefficients,leftProduct_value]
  have hg : gramPair (C.metricBlock g ρ j y) (symbol (Q.coefficients j) y (realCovector u) v) v =
      (ρ.density j y : ℂ) * (g.form p).inner (L (symbol (Q.coefficients j) y (realCovector u) v)) (L v) :=
    hermitianBlock_pair _ _ _ _ _
  rw [hg,Complex.re_ofReal_mul,mul_assoc,mul_left_comm ((-1:ℝ)^m)]
  exact mul_pos (by positivity) (mul_pos (ρ.positive j y hy) hp)

end ANNS.SmoothBundle.CoordinateCover
