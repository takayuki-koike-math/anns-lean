module

public import ANNS.ChapterI.GreeneDensityTranspose

/-! # From real distributions of order zero to the LF dual used in I.8.40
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
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

/-- Only the values on test functions will be used. Extension off that subspace
allows algebraic compositions to avoid transports of dependent supports. -/
abbrev Functional (X : Type*) := (X → ℝ) →ₗ[ℝ] ℝ

def OrderZero (U : Set (Chart n)) (L : Functional (Chart n)) : Prop :=
  ∀ K ⊆ U,IsCompact K → ∃ c : ℝ,0 ≤ c ∧ ∀ f : Chart n → ℝ,ContDiff ℝ ∞ f →
    tsupport f ⊆ K → ∀ r : ℝ,0 ≤ r → (∀ y,|f y| ≤ r) → |L f| ≤ c * r

variable (L : Functional (Chart n)) (Ω : Opens (Chart n))

def complexify : (Chart n → ℂ) →ₗ[ℂ] ℂ where
  toFun F := ⟨L (fun y ↦ (F y).re),L (fun y ↦ (F y).im)⟩
  map_add' F G := by
    have hh (p : ℂ →ₗ[ℝ] ℝ) :
        L (fun y ↦ p ((F+G) y)) = L (fun y ↦ p (F y)) + L (fun y ↦ p (G y)) := by
      simp only [Pi.add_apply,map_add]
      exact L.map_add _ _
    exact Complex.ext (hh Complex.reLm) (hh Complex.imLm)
  map_smul' c F := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    apply Complex.ext
    · rw [Complex.mul_re]
      change L (fun y ↦ (c * F y).re) = c.re * L (fun y ↦ (F y).re) - c.im * L (fun y ↦ (F y).im)
      rw [show (fun y ↦ (c * F y).re) =
          c.re • (fun y ↦ (F y).re) - c.im • (fun y ↦ (F y).im) by funext y; simp,map_sub,map_smul,map_smul]
      rfl
    · rw [Complex.mul_im]
      change L (fun y ↦ (c * F y).im) = c.re * L (fun y ↦ (F y).im) + c.im * L (fun y ↦ (F y).re)
      rw [show (fun y ↦ (c * F y).im) =
          c.re • (fun y ↦ (F y).im) + c.im • (fun y ↦ (F y).re) by funext y; simp,map_add,map_smul,map_smul]
      rfl

def complexTest : TestFunctions.Space Ω →ₗ[ℂ] ℂ where
  toFun F := complexify L F
  map_add' F G := (complexify L).map_add F G
  map_smul' c F := (complexify L).map_smul c F

theorem comp_support {X F G : Type*} [TopologicalSpace X] [Zero F] [Zero G]
    (p : F → G) (hp : p 0 = 0) (f : X → F) :
    tsupport (fun y ↦ p (f y)) ⊆ tsupport f :=
  closure_mono (fun _ h e ↦ h ((congrArg p e).trans hp))

theorem complex_continuous (h : OrderZero Ω L) : Continuous (complexTest L Ω) := by
  apply (TestFunction.continuous_iff_continuous_comp (complexTest L Ω)).mpr
  intro K hs
  obtain ⟨c,_,hc⟩ := h K hs K.isCompact
  let i := TestFunctions.inclusion Ω hs
  let j := (TestFunction.toBoundedContinuousFunctionCLM ℂ).comp i
  let t := (complexTest L Ω).comp i.toLinearMap
  change Continuous t
  apply continuous_of_continuousAt_zero t
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun f ↦ c * ‖j f‖ + c * ‖j f‖) ?_ ?_
  · intro f
    have H (p : ℂ →L[ℝ] ℝ) (hp : ∀ z,|p z| ≤ ‖z‖) :
        |L (fun y ↦ p (i f y))| ≤ c * ‖j f‖ := by
      refine hc _ (p.contDiff.comp (i f).contDiff)
        ((comp_support p (map_zero p) _).trans ?_) _ (norm_nonneg _) ?_
      · exact f.tsupport_subset
      · exact fun y ↦ (hp _).trans ((j f).norm_coe_le_norm y)
    exact (Complex.norm_le_abs_re_add_abs_im (t f)).trans
      (add_le_add (H Complex.reCLM Complex.abs_re_le_norm) (H Complex.imCLM Complex.abs_im_le_norm))
  · simpa using (((j.continuous.tendsto 0).norm.const_mul c).add
      ((j.continuous.tendsto 0).norm.const_mul c))

def realDistribution (h : OrderZero Ω L) : LocalDistribution Ω :=
  ⟨complexTest L Ω,complex_continuous L Ω h⟩

theorem realDistribution_value (h : OrderZero Ω L) (hf : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ Ω) :
    distributionValue (realDistribution L Ω h) F = complexify L F := by
  change distributionValue _ (show TestFunctions.Space Ω from ⟨F,hf,hc,hs⟩) = _
  rw [distributionValue_test]
  rfl

end ANNS.GreeneWu
