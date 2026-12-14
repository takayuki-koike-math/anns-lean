module

public import ANNS.ChapterI.EllipticDistributionGluing

/-! # Smooth sections define actual distributional sections by integration against test densities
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
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)


def inducedCoefficient (s : C.compatible) (j : C.Index) (a : Fin r) :
    LocalDistribution (C.distributionDomain j) :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ).flip volume (s.val j a).val

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in

theorem inducedCoefficient_pair (s : C.compatible) (j : C.Index) :
    IsRepresentative (C.inducedCoefficient s j)
      (fun a y ↦ C.coordinateValue s j y a) (C.chart j).target := by
  intro a f hf hc hs
  let F : TestFunctions.Space (C.distributionDomain j) := ⟨f,hf,hc,hs⟩
  change distributionValue _ F = _
  have hi : LocallyIntegrableOn (s.val j a).val (C.distributionDomain j) volume :=
    (s.val j a).property.1.continuousOn.locallyIntegrableOn (C.chart j).open_target.measurableSet
  rw [distributionValue_test,inducedCoefficient,TestFunction.integralAgainstBilinCLM_eq_integral hi]
  rfl

def asDistribution (s : C.compatible) : C.DistributionSection where
  coeff := C.inducedCoefficient s
  transition j k a f hf hc hs := by
    have he : EqOn (fun y ↦ C.coordinateValue s j y a)
        (C.moveCoefficient j k a (fun b y ↦ C.coordinateValue s k y b))
        (C.mixedTransition C j k).source := fun _ hy ↦ C.coordinateFamily_mixed s j k hy a
    rw [C.inducedCoefficient_pair s j a _ hf hc (hs.trans inter_subset_left),
      density_local he hs,C.moveCoefficient_integral j k a (w := fun b y ↦ C.coordinateValue s k y b)
        (fun b ↦ (s.val k b).property.1) hf hc hs]
    apply Finset.sum_congr rfl
    intro b _
    obtain ⟨h1,h2,h3⟩ := C.moveComponent_test j k a b hf hc hs
    exact (C.inducedCoefficient_pair s k b _ h1 h2 h3).symm

theorem represents_asDistribution (s : C.compatible) : C.RepresentsSection (C.asDistribution s) s :=
  C.inducedCoefficient_pair s

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in

theorem distribution_ext {T T' : C.DistributionSection}
    (h : ∀ j a,T.coeff j a = T'.coeff j a) : T = T' := by
  cases T
  cases T'
  congr
  exact funext fun j ↦ funext (h j)

theorem represents_iff_distribution_eq (T : C.DistributionSection) (s : C.compatible) :
    C.RepresentsSection T s ↔ T = C.asDistribution s := by
  refine ⟨fun h ↦ C.distribution_ext (fun j a ↦ ?_),fun h ↦ h.symm ▸ C.represents_asDistribution s⟩
  apply ContinuousLinearMap.ext
  intro f
  rw [← distributionValue_test,← distributionValue_test ((C.asDistribution s).coeff j a),
    h j a f f.contDiff f.hasCompactSupport f.tsupport_subset,
    C.represents_asDistribution s j a f f.contDiff f.hasCompactSupport f.tsupport_subset]

theorem asDistribution_injective : Injective C.asDistribution := by
  intro s t h
  exact C.unique_representative (C.represents_asDistribution s)
    ((C.represents_iff_distribution_eq _ _).mpr h)

end ANNS.SmoothBundle.CoordinateCover
