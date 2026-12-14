module

public import ANNS.ChapterI.GardingBundleLocalization
public import ANNS.ChapterI.GardingCompactRemainder
public import ANNS.ChapterI.SobolevCompactRemainder

/-! # Recovering all Sobolev jets from the sum of localized positive energies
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

theorem garding_concentration (hm : 0 < m) (h : C.PositivePrincipal g Q)
    (hg : C.SmoothHermitian g) (ρ : C.PositiveChartDensity) (hρ : C.SmoothDensity ρ) :
    ∃ R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source),
      EllipticEstimate.Concentration (C.sobolevInclusion P m)
        (C.sobolevLower P (Nat.sub_le m 1)) (fun f ↦ (C.sobolevMetricInner R g ρ (Q.map f) f).re) := by
  obtain ⟨R,hR⟩ := C.garding_partition P g Q hm h hg ρ hρ
  refine ⟨R,?_⟩
  intro f hb hl
  simp only [sobolevLower_inclusion] at hl
  have hv (i : R.Index) : ∃ E : ℕ → ℝ,(∀ t,0 ≤ E t) ∧
      Tendsto (fun t ↦ (C.sectionAction R g Q ρ (f t) i).re - E t) atTop (𝓝 0) ∧
      (Tendsto E atTop (𝓝 0) → ∀ (α : MultiIndex n m) (a : Fin r),
        Tendsto (fun t ↦ ‖jet α (C.sobolevCoordinateLM R i a (f t))‖) atTop (𝓝 0)) := by
    obtain ⟨j,he,hs,D,_,hd⟩ := hR i
    obtain ⟨E,hE,ht⟩ := C.garding_component P g Q R hg ρ hρ hb hl i j he hs hd
    refine ⟨E,fun t ↦ (ht t).1,hE,?_⟩
    intro hz α a
    have h₂ : Tendsto (fun t ↦ ‖jet α (C.sobolevCoordinateLM R i a (f t))‖^2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ (ht t).2 α a)
        (by simpa only [mul_zero] using hz.const_mul D)
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h₂.sqrt
  choose E hn ht hz using hv
  refine ⟨fun t ↦ ∑ i,E i t,fun t ↦ Finset.sum_nonneg (fun i _ ↦ hn i t),?_,?_⟩
  · simp only [metricAction_sum]
    simpa only [Finset.sum_const_zero,Finset.sum_sub_distrib] using
      tendsto_finsetSum Finset.univ (fun i _ ↦ ht i)
  intro hs
  have he (i : R.Index) : Tendsto (E i) atTop (𝓝 0) :=
    squeeze_zero (hn i) (fun t ↦ Finset.single_le_sum (f := fun j ↦ E j t)
      (fun j _ ↦ hn j t) (Finset.mem_univ i)) hs
  apply C.sobolev_null_change R P
  apply C.sobolev_null_of_jets R
  intro i a l hle α
  by_cases h' : l = m
  · subst l
    exact hz i (he i) α a
  exact C.sobolev_null_jet R (C.sobolev_null_change P R _ hl) i a (by omega) α

end ANNS.SmoothBundle.CoordinateCover
