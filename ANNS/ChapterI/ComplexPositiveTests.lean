module

public import ANNS.ChapterI.SubharmonicCriterion

/-! # ANNS Mini-Exercise I.9.6 · a.e. real data and complex tests
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}
open scoped ContDiff Laplacian
open Radial TopologicalSpace
variable {Ω : Opens ℂ}

open scoped ComplexOrder
variable {f g : ℂ → ℂ}

/-- The regular current and its mixed derivative for a complex representative. -/
def complexCurrent (Ω : Opens ℂ) (f : ℂ → ℂ) : StrongDual ℂ (Test Ω) :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume f

def complexIDDbar (Ω : Opens ℂ) (f : ℂ → ℂ) : StrongDual ℂ (Test Ω) :=
  (2 : ℂ) • ((complexCurrent Ω f).comp (dz.comp dbar))

theorem complexCurrent_congr (hf : LocallyIntegrableOn f Ω)
    (he : f =ᵐ[volume.restrict Ω] g) : complexCurrent Ω f = complexCurrent Ω g := by
  apply ContinuousLinearMap.ext
  intro φ
  unfold complexCurrent
  rw [TestFunction.integralAgainstBilinCLM_eq_integral hf,
    TestFunction.integralAgainstBilinCLM_eq_integral (hf.congr he)]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp he] with x hx
  by_cases hu : x ∈ Ω
  · rw [hx hu]
  · simp [image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport (⇑φ) from fun h ↦ hu (φ.tsupport_subset h))]

theorem complexIDDbar_real (hf : LocallyIntegrableOn f Ω)
    (hr : ∀ᵐ z ∂volume.restrict Ω,(f z).im = 0) :
    complexIDDbar Ω f = iDDbar Ω (fun z ↦ (f z).re) := by
  have he : f =ᵐ[volume.restrict Ω] fun z ↦ ((f z).re : ℂ) := by
    filter_upwards [hr] with z hz using Complex.ext rfl hz
  rw [complexIDDbar,complexCurrent_congr hf he]
  rfl

/-- Positivity on all nonnegative complex tests is the same as positivity
of the real component on complexifications of nonnegative real tests. -/
theorem semiPositive_complex_tests (hv : LocallyIntegrableOn v Ω) :
    SemiPositive Ω v ↔ ∀ φ : Test Ω,(∀ z,0 ≤ φ z) → 0 ≤ iDDbar Ω v φ := by
  constructor
  · intro h φ hφ
    let ψ : RealTest Ω := TestFunction.postcompCLM Complex.reCLM φ
    have e : φ = complexTest ψ := by
      apply TestFunction.ext
      intro x
      exact Complex.ext rfl (Complex.nonneg_iff.mp (hφ x)).2.symm
    rw [e,Complex.nonneg_iff]
    refine ⟨h ψ (fun x ↦ (Complex.nonneg_iff.mp (hφ x)).1),?_⟩
    rw [iDDbar_real hv]
    simp
  · intro h φ hφ
    exact (Complex.nonneg_iff.mp (h (complexTest φ)
      (fun z ↦ Complex.nonneg_iff.mpr ⟨hφ z,rfl⟩))).1

/-- I.9.6 in the literal a.e. real formulation, including uniqueness on Ω.
Complex order is the partial order on horizontal lines. -/
theorem mini_exercise_9_6_complex (hf : LocallyIntegrableOn f Ω)
    (hr : ∀ᵐ z ∂volume.restrict Ω,(f z).im = 0) :
    (∃! w : Ω → WithBot ℝ,∃ u,Represents Ω (fun z ↦ (f z).re) u ∧ w = fun x : Ω ↦ u (x:ℂ)) ↔
      ∀ φ : Test Ω,(∀ z,0 ≤ φ z) → 0 ≤ complexIDDbar Ω f φ := by
  have hv : LocallyIntegrableOn (fun z ↦ (f z).re) Ω :=
    Complex.reCLM.locallyIntegrableOn_comp hf
  rw [complexIDDbar_real hf hr,← semiPositive_complex_tests hv]
  constructor
  · rintro ⟨_,⟨u,h,_⟩,_⟩
    exact (mini_exercise_9_6 hv).mp ⟨u,h⟩
  · exact mini_exercise_9_6_existsUnique hv

end ANNS.OneVariable
