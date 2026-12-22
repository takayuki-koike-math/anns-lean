module

public import ANNS.ChapterIII.PositiveForms
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # ANNS III.2.96. Finite complex linear combinations of finite Borel measures on a prescribed locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Coefficients

open MeasureTheory Filter Set Complex
open scoped Topology Classical BoundedContinuousFunction

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] {D : Set X} {μ : Measure Y} {τ : Y → X}

def ordinary (D : Set X) : Set ((X →ᵇ ℂ) → ℂ) :=
  {T | ∃ ν : Measure X,IsFiniteMeasure ν ∧
    (∀ B : Set X,MeasurableSet B → Disjoint B D → ν B = 0) ∧
    ∀ a : X →ᵇ ℂ,T a = ∫ x,a x ∂ν}

def measures (D : Set X) : Submodule ℂ ((X →ᵇ ℂ) → ℂ) :=
  Submodule.span ℂ (ordinary D)

omit [BorelSpace X] in
theorem bounded {T : (X →ᵇ ℂ) → ℂ} (ht : T ∈ measures D) :
    ∃ M : ℝ,0 ≤ M ∧ ∀ a, ‖T a‖ ≤ M * ‖a‖ := by
  induction ht using Submodule.span_induction with
  | mem S hs =>
    obtain ⟨ν,hn,_,he⟩ := hs
    refine ⟨ν.real univ,measureReal_nonneg,fun a ↦ ?_⟩
    rw [he,mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall a.norm_coe_le_norm)
  | zero => exact ⟨0,le_rfl,fun _ ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨M,hm,he⟩ := hf
    obtain ⟨N,hn,hd⟩ := hg
    refine ⟨M+N,add_nonneg hm hn,fun a ↦ ?_⟩
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (he a) (hd a))
  | smul r f _ hf =>
    obtain ⟨M,hm,he⟩ := hf
    refine ⟨‖r‖*M,mul_nonneg (norm_nonneg _) hm,fun a ↦ ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he a) (norm_nonneg _)

def weighted (τ : Y → X) (μ : Measure Y) (f : Y → ℂ) (a : X →ᵇ ℂ) : ℂ :=
  ∫ y,a (τ y) * f y ∂μ

theorem product_integrable (ht : AEMeasurable τ μ) {f : Y → ℂ}
    (hf : Integrable f μ) (a : X →ᵇ ℂ) : Integrable (fun y ↦ a (τ y) * f y) μ :=
  hf.bdd_mul (a.continuous.measurable.comp_aemeasurable ht).aestronglyMeasurable
    (Eventually.of_forall (fun y ↦ a.norm_coe_le_norm (τ y)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Coefficients
