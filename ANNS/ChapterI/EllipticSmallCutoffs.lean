module

public import ANNS.ChapterI.EllipticLocalizationBound
public import ANNS.ChapterI.EllipticCutMass

/-! # The shifted kernel vanishes if compact sets admit cutoffs of arbitrarily small slope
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
variable [T2Space M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    [IsLocallyFiniteMeasure μ]

open scoped Bundle
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (Q : C.DifferentialOperator 2)
    (L : C.compactSections →ₗ[ℂ] ℂ)

theorem vanishing_of_small_cutoffs [μ.IsOpenPosMeasure] (hw : SmallCutoffs n M)
    (hq : C.LaplaceType Q) (ht : C.SymmetricOnTests g μ Q)
    (hp : C.NonnegativeOnTests g μ Q) (he : C.ShiftKernel Q L)
    (hb : C.IntegrallyBounded g L (μ := μ))
    (s : C.compatible) (hr : ∀ t : C.compactSections,L t = C.paired g μ s t.val) :
    s = 0 := by
  obtain ⟨c,hc,hb⟩ := hb
  have hs := C.defect_equation g μ Q L ht he s hr
  apply C.glue_injective
  funext x
  obtain ⟨a,ha,h₁,_,ha',ha0⟩ := compact_cutoff (n := n) (isCompact_singleton (x := x))
    isOpen_univ (subset_univ _)
  let t := C.realCut ha s
  have h1 := C.realCut_test ha h₁ (subset_univ _) s
  have heps (ε : ℝ) (hε : 0 < ε) : (C.paired g μ t t).re ≤ ε^2 * c := by
    obtain ⟨u,hu,h₂,hu1,hu'⟩ := hw (tsupport a) h₁ ε hε
    obtain ⟨b,hb',h₃,_,hb1,hb0⟩ := compact_cutoff (n := n)
      (show IsCompact (tsupport u) from h₂) isOpen_univ (subset_univ _)
    have hle (y : M) : (a y)^2 ≤ (u y)^2 := by
      by_cases hy : y ∈ tsupport a
      · rw [hu1 _ hy,one_pow]
        exact pow_le_one₀ (ha0 y).1 (ha0 y).2
      rw [image_eq_zero_of_notMem_tsupport hy,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    exact (C.paired_cut_mono g μ ha hu s h₁ h₂ hle).trans
      ((C.localization_bound g μ hu hb' Q hq ht hp hs h₂ h₃
        (small_cutoff_bound hu' (fun y hy ↦ interior_subset (hb1 hy)))).trans
          (mul_le_mul_of_nonneg_left (C.cut_self_bound g μ hb' h₃ hb0 s L hc hb hr) (sq_nonneg _)))
  have htend : Tendsto (fun ε : ℝ ↦ ε^2 * c) (𝓝[>] 0) (𝓝 0) := by
    have he' : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (he'.pow 2).mul_const c
  have hz : t = 0 := (C.paired_self_zero g μ h1).mp
    (le_antisymm (ge_of_tendsto htend (eventually_mem_nhdsWithin.mono heps)) (C.paired_nonneg g μ h1))
  have hx : C.glue t x = C.glue 0 x := congrArg (fun f ↦ C.glue f x) hz
  rwa [show t = C.realCut ha s from rfl,C.realCut_glue,show a x = 1 from interior_subset (ha' (mem_singleton x)),
    Complex.ofReal_one,one_smul] at hx

end ANNS.SmoothBundle.CoordinateCover
