module

public import ANNS.ChapterI.CircleDeRhamCohomology
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Closed zero-forms on the actual circle are exactly constants

The proof uses the mean value theorem on the real periodic lift, then the
proved identification of native zero-forms and smooth periodic functions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.CircleForms
open CircleSobolev CircleStandard ManifoldSimplexCurrents ManifoldExteriorDerivative
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def constantFunction (c : ℂ) : smoothCircle := ⟨ContinuousMap.const _ c,by
  change ContDiff ℝ ∞ (fun _ : ℝ ↦ c)
  exact contDiff_const⟩

theorem derivative_constant (c : ℂ) : smoothDerivative 1 (constantFunction c)=0 := by
  apply smoothCircle_ext_lift
  intro t
  rw [smoothDerivative_coe,iteratedDeriv_one]
  exact deriv_const t c

theorem derivative_zero_iff_constant (f : smoothCircle) :
    smoothDerivative 1 f=0 ↔ f=constantFunction (f.val 0) := by
  constructor
  · intro hf
    have hd (t : ℝ) : deriv (fun s : ℝ ↦ f.val (s : AddCircle (2*Real.pi))) t=0 := by
      have h := congrArg (fun g : smoothCircle ↦ g.val (t : AddCircle (2*Real.pi))) hf
      change (smoothDerivative 1 f).val (t : AddCircle (2*Real.pi))=0 at h
      simpa only [smoothDerivative_coe,iteratedDeriv_one] using h
    apply smoothCircle_ext_lift
    intro t
    exact is_const_of_deriv_eq_zero ((smoothCircle_contDiff f).differentiable (by simp)) hd t 0
  · intro hf
    rw [hf,derivative_constant]

variable (A : Centers)

theorem closed_zero_iff_constant (η : SmoothForms (m := 0) A) :
    smoothD A η=0 ↔ η=zeroForm A (constantFunction ((zeroCoefficient A η).val 0)) := by
  rw [← (oneCoefficientEquiv A).map_eq_zero_iff]
  change oneCoefficient A (smoothD A η)=0 ↔ _
  rw [coefficient_d,derivative_zero_iff_constant]
  constructor
  · intro h
    simpa only [zeroForm_zeroCoefficient] using congrArg (zeroForm A) h
  · intro h
    have he := congrArg (zeroCoefficient A) h
    simpa only [zeroCoefficient_zeroForm] using he

def closedZeroValue : (smoothDCLM (p := 0) A).ker →ₗ[ℂ] ℂ :=
  ((ContinuousMap.evalCLM ℂ (0 : AddCircle (2*Real.pi))).toLinearMap.comp
    (smoothCircle.subtype.comp (zeroCoefficient A))).comp (smoothDCLM (p := 0) A).ker.subtype

theorem closedZeroValue_bijective : Bijective (closedZeroValue A) := by
  constructor
  · intro f g h
    apply Subtype.ext
    have hf := (closed_zero_iff_constant A f.val).mp f.property
    have hg := (closed_zero_iff_constant A g.val).mp g.property
    rw [hf,hg]
    exact congrArg (fun c ↦ zeroForm A (constantFunction c)) h
  · intro c
    refine ⟨⟨zeroForm A (constantFunction c),?_⟩,?_⟩
    · change smoothD A (zeroForm A (constantFunction c))=0
      rw [d_zeroForm,derivative_constant]
      exact (oneCoefficientEquiv A).injective (by
        change oneCoefficient A (oneForm A 0)=oneCoefficient A 0
        rw [oneCoefficient_oneForm,map_zero])
    · change (zeroCoefficient A (zeroForm A (constantFunction c))).val 0=c
      rw [zeroCoefficient_zeroForm]
      rfl

def zeroDeRhamEquiv : (smoothDCLM (p := 0) A).ker ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (closedZeroValue A) (closedZeroValue_bijective A)

theorem zeroDeRham_finrank : Module.finrank ℂ (smoothDCLM (p := 0) A).ker=1 := by
  rw [(zeroDeRhamEquiv A).finrank_eq]
  exact Module.finrank_self ℂ

end ANNS.CircleForms
