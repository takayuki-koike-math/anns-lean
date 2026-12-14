module

public import ANNS.ChapterI.GreeneEvaluation
public import ANNS.ChapterI.EllipticDistributionEmbedding
public import ANNS.ChapterI.BundleKernelSeparation

/-! # Continuous scalar functions are uniquely determined by their local test integrals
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

namespace ANNS.GreeneWu
open Module

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}

theorem continuous_representative {u : Chart n → ℂ} (ho : IsOpen U) (hu : ContinuousOn u U) :
    ∃ T : Fin 1 → LocalDistribution (⟨U,ho⟩ : Opens (Chart n)),
      IsRepresentative T (fun _ ↦ u) U := by
  let Ω : Opens (Chart n) := ⟨U,ho⟩
  let t : LocalDistribution Ω :=
    TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ).flip volume u
  refine ⟨fun _ ↦ t,?_⟩
  intro a f hf hc hs
  let F : TestFunctions.Space Ω := ⟨f,hf,hc,hs⟩
  change distributionValue t F = _
  have hi : LocallyIntegrableOn u Ω volume := hu.locallyIntegrableOn ho.measurableSet
  rw [distributionValue_test]
  unfold t
  rw [TestFunction.integralAgainstBilinCLM_eq_integral hi]
  rfl

theorem continuous_density_ae {u v : Chart n → ℂ} (ho : IsOpen U)
    (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (h : ∀ f : Chart n → ℂ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      densityPair u f = densityPair v f) :
    ∀ᵐ y ∂volume,y ∈ U → u y = v y := by
  have he : ∀ᵐ y ∂volume,y ∈ U → (u-v) y = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hu.sub hv).locallyIntegrableOn ho.measurableSet)
    intro g hg hc hs
    let Ω : Opens (Chart n) := ⟨U,ho⟩
    let t : TestFunction Ω ℝ ⊤ := ⟨g,hg,hc,hs⟩
    have iu : Integrable (fun y ↦ g y • u y) volume :=
      t.integrable_smul (hu.locallyIntegrableOn ho.measurableSet)
    have iv : Integrable (fun y ↦ g y • v y) volume :=
      t.integrable_smul (hv.locallyIntegrableOn ho.measurableSet)
    have hh := h (fun y ↦ (g y : ℂ)) (Complex.ofRealCLM.contDiff.comp hg)
      (by simpa [HasCompactSupport,tsupport,Function.support] using hc)
      (by simpa [tsupport,Function.support] using hs)
    simp only [Pi.sub_apply,smul_sub,integral_sub iu iv]
    rw [sub_eq_zero]
    simpa only [densityPair,Complex.real_smul,mul_comm] using hh
  filter_upwards [he] with y hy
  exact fun h' ↦ sub_eq_zero.mp (hy h')

end ANNS.GreeneWu
