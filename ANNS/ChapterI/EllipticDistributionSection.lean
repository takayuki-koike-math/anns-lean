module

public import ANNS.ChapterI.EllipticDistributionTransport

/-! # Distributional sections of a smooth complex vector bundle

In local frames the coefficients are continuous complex-linear functionals on actual LF test spaces. Compatibility is tested with the ordinary matrix change of frame and the absolute Jacobian of the inverse chart.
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


def distributionDomain (j : C.Index) : Opens (Chart n) :=
  ⟨(C.chart j).target,(C.chart j).open_target⟩

def moveComponent (j k : C.Index) (a b : Fin r) (f : Chart n → ℂ) : Chart n → ℂ :=
  moveDensity (C.mixedTransition C j k) (fun z ↦ C.mixedMatrix C j k z a b) f

structure DistributionSection where
  coeff : ∀ j,Fin r → LocalDistribution (C.distributionDomain j)
  transition : ∀ j k a,∀ f : Chart n → ℂ,ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ (C.mixedTransition C j k).source →
      distributionValue (coeff j a) f = ∑ b,distributionValue (coeff k b) (C.moveComponent j k a b f)

def RepresentsSection (T : C.DistributionSection) (s : C.compatible) : Prop :=
  ∀ j,IsRepresentative (T.coeff j) (fun a y ↦ C.coordinateValue s j y a) (C.chart j).target

def DistributionAction {m : ℕ} (Q : C.DifferentialOperator m) (T : C.DistributionSection)
    (s : C.compatible) : Prop :=
  ∀ j,DistributionEquation (C.chart j).target (Q.coefficients j) (T.coeff j)
    (fun a y ↦ C.coordinateValue s j y a)

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem density_transition_smooth (j k : C.Index) :
    ContDiffOn ℝ ∞ (C.mixedTransition C j k) (C.mixedTransition C j k).source :=
  SmoothChartLocalLp.transition_smooth _ _ (C.chart_smooth _) (C.chart_smooth _)

theorem moveComponent_test (j k : C.Index) (a b : Fin r)
    {f : Chart n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (C.mixedTransition C j k).source) :
    ContDiff ℝ ∞ (C.moveComponent j k a b f) ∧ HasCompactSupport (C.moveComponent j k a b f) ∧
      tsupport (C.moveComponent j k a b f) ⊆ (C.chart k).target := by
  obtain ⟨h1,h2,h3⟩ := moveDensity_test _ (C.density_transition_smooth j k)
    (C.density_transition_smooth k j) (C.mixedMatrix_smooth C j k a b) hf hc hs
  refine ⟨h1,h2,h3.trans ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ((C.mixedTransition C j k).mapsTo (hs hy)).1

theorem moveComponent_integral (j k : C.Index) (a b : Fin r)
    {f : Chart n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (C.mixedTransition C j k).source) (v : Chart n → ℂ) :
    densityPair v (C.moveComponent j k a b f) = densityPair
      (fun y ↦ C.mixedMatrix C j k y a b * v (C.mixedTransition C j k y)) f :=
  density_change _ (C.density_transition_smooth j k) (C.density_transition_smooth k j)
    (C.mixedMatrix_smooth C j k a b) hf hc hs v

end ANNS.SmoothBundle.CoordinateCover
