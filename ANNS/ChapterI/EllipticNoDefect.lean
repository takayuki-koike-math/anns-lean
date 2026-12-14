module

public import ANNS.ChapterI.EllipticSmallCutoffs
public import ANNS.ChapterI.GraphCoreTheorem

/-! # ANNS I.8.63 — density of the shifted range for Laplace type operators

All analytic and geometric estimates except construction of cutoffs are discharged. Compactness of the base is unnecessary.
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

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
open scoped ComplexConjugate
variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n μ)
variable [T2Space M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (Q : C.DifferentialOperator 2)

include hμ in
theorem no_defect (hg : C.SmoothHermitian g) (hw : SmallCutoffs n M)
    (hq : C.LaplaceType Q) (hell : C.IsElliptic Q) (ht : C.SymmetricOnTests g μ Q)
    (hp : C.NonnegativeOnTests g μ Q) :
    GraphCore.NoDefect (C.testInclusion g μ) (C.compactDifferentialOperator Q) := by
  intro u hu
  let L := C.byInner g μ u
  have he : C.ShiftKernel Q L := by
    intro f
    change inner ℂ u (C.testInclusion g μ (C.compactDifferentialOperator Q f + f)) = 0
    rw [map_add,add_comm,← inner_conj_symm,hu,map_zero]
  have hb := C.byInner_bound g μ u
  obtain ⟨s,hr⟩ := C.defect_smooth g hμ L Q hg hb (by decide) hell he
  have hs := C.vanishing_of_small_cutoffs g μ Q L hw hq ht hp he hb s hr
  have he' (v) : inner ℂ u v = 0 := by
    refine (C.testInclusion_dense g μ).induction_on v
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) ?_
    intro f
    exact (hr f).trans (by rw [hs,C.paired_zero])
  exact inner_self_eq_zero.mp (he' u)

end ANNS.SmoothBundle.CoordinateCover
