module

public import ANNS.ChapterI.GardingRefinement
public import ANNS.ChapterI.GardingSectionAction
public import ANNS.ChapterI.EllipticBundleLocalization

/-! # The local Gårding estimate applied to a concentrating sequence of sections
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

variable (R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in

theorem garding_component (hg : C.SmoothHermitian g) (ρ : C.PositiveChartDensity)
    (hρ : C.SmoothDensity ρ) {f : ℕ → C.compatible}
    (hb : ∀ t,‖C.sobolevInclusion P m (f t)‖ ≤ 1)
    (hl : Tendsto (fun t ↦ C.sobolevInclusion P (m-1) (f t)) atTop (𝓝 0))
    (i : R.Index) (j : P.Index) (he : R.chart i = P.chart j)
    (hs : tsupport (R.weight i) ⊆ support (P.weight j))
    {D : ℝ} (hd : HasGardingBound (C.energyCoefficients g Q ρ (R.chart i)) (C.sobolevCarrier R i) D) :
    ∃ E : ℕ → ℝ,Tendsto (fun t ↦ (C.sectionAction R g Q ρ (f t) i).re - E t) atTop (𝓝 0) ∧
      ∀ t,0 ≤ E t ∧ ∀ (α : MultiIndex n m) (a : Fin r),
        ‖jet α (C.sobolevCoordinateLM R i a (f t))‖^2 ≤ D * E t := by
  let U := C.weightWindow P j
  let K := C.sobolevCarrier R i
  have hK := C.sobolevCarrier_compact R i
  have hu := C.carrier_in_window P R i j he hs
  have ht : U ⊆ (C.chart (R.chart i)).target := by rw [he]; exact inter_subset_left
  let F := fun a t y ↦ C.coordinateValue (f t) (R.chart i) y a
  have h₁ (a : Fin r) : NullJets U K (m-1) (F a) := by
    unfold F
    rw [he]
    exact C.null_unweighted P hl j a hK hu
  have h₂ (σ : ℕ → ℂ) (hσ : Tendsto σ atTop (𝓝 0)) (a : Fin r) :
      NullJets U K m (scaled σ (F a)) := by
    have h : Tendsto (fun t ↦ C.sobolevInclusion P m (σ t • f t)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hσ)
      intro t
      rw [map_smul,norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb t)
    apply (C.null_unweighted P h j a hK hu).congr (C.weightWindow_open P j) hu
    intro t y hy
    have ht' : y ∈ (C.chart (P.chart j)).target := hy.1
    simp only [F,he,scaled,← C.coordinateEvaluation_apply _ _ ht',map_smul,Pi.smul_apply,smul_eq_mul]
  refine garding_local (C.weightWindow_open P j) hu hK
    (fun z a b ↦ (C.energyCoefficients_smooth g Q hg hρ (R.chart i) z a b).mono ht)
    (C.extendedWeight_smooth R i) (C.extendedWeight_support R i) hd h₁ h₂
    (fun t a ↦ C.sobolevCoordinateLM R i a (f t)) ?_
  intro t a y
  change C.sobolevCoordinate R (f t) i a y = C.extendedWeight R i y * C.coordinateValue (f t) (R.chart i) y a
  simpa only [one_smul,one_mul] using (C.extendedWeight_scaled R i a (f t) 1 y).symm

end ANNS.SmoothBundle.CoordinateCover
