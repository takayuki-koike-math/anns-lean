module

public import ANNS.ChapterI.L1FourierRepresentation
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Identifying actual locally integrable representatives of distributions

The comparison works across different Lp exponents and after multiplication
by a temperate coefficient. Its conclusion is a.e. equality of the actual
functions, obtained from compact smooth tests and the fundamental lemma.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap FourierTransform BoundedContinuousFunction ContDiff

namespace ANNS.FourierRegularity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem ae_eq_of_schwartz_integrals {f g : E → F}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : ∀ φ : 𝓢(E,ℂ),(∫ x,φ x • f x) = ∫ x,φ x • g x) :
    f =ᵐ[volume] g := by
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg) (by
    intro φ hφ hc
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
    have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
    have he := h (hc'.toSchwartzMap hs)
    have hfi := hf.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    have hgi := hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    simp only [Pi.sub_apply,smul_sub,integral_sub hfi hgi]
    simpa using sub_eq_zero.mpr he)
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

theorem lp_ae_eq_of_distribution {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : Lp F p (volume : Measure E)) (g : Lp F q (volume : Measure E))
    (h : (f : 𝓢'(E,F)) = (g : 𝓢'(E,F))) : (f : E → F) =ᵐ[volume] g := by
  apply ae_eq_of_schwartz_integrals ((Lp.memLp f).locallyIntegrable Fact.out)
    ((Lp.memLp g).locallyIntegrable Fact.out)
  intro φ
  simpa only [Lp.toTemperedDistribution_apply] using congrArg (fun T : 𝓢'(E,F) ↦ T φ) h

theorem bounded_ae_eq_of_distribution {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : E →ᵇ F) (g : Lp F p (volume : Measure E))
    (h : boundedDistribution f = (g : 𝓢'(E,F))) : (f : E → F) =ᵐ[volume] g := by
  exact (f.memLp_top (μ := volume)).coeFn_toLp.symm.trans
    (lp_ae_eq_of_distribution _ g h)

theorem multiplier_ae_eq_of_distribution {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : E → ℂ) (ha : a.HasTemperateGrowth)
    (f : Lp F p (volume : Measure E)) (g : Lp F q (volume : Measure E))
    (h : TemperedDistribution.smulLeftCLM F a (f : 𝓢'(E,F)) = (g : 𝓢'(E,F))) :
    (fun x ↦ a x • f x) =ᵐ[volume] g := by
  apply ae_eq_of_schwartz_integrals
    (LocallyIntegrable.continuous_smul ha.1.continuous
      ((Lp.memLp f).locallyIntegrable Fact.out))
    ((Lp.memLp g).locallyIntegrable Fact.out)
  intro φ
  have he := congrArg (fun T : 𝓢'(E,F) ↦ T φ) h
  simpa [TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply,SchwartzMap.smulLeftCLM_apply_apply ha,
    smul_smul,mul_comm] using he

end ANNS.FourierRegularity
