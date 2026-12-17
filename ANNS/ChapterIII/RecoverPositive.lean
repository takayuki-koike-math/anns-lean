module

public import ANNS.ChapterIII.PositiveDensity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # ANNS III.1.5. Recovering pointwise positivity with compactly supported tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

open MeasureTheory Matrix Positivity
open scoped ComplexOrder Matrix

variable {n p q : ℕ} {Ω : Opens (H n)}

variable (μ : Measure (H n)) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {f : H n → ℂ}

theorem recover_component (hf : ContDiffOn ℝ ∞ f Ω)
    (hp : ∀ φ : Test Ω, (∀ y, 0 ≤ φ y) → 0 ≤ regular μ Ω f φ)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, 0 ≤ z → 0 ≤ L z) (x : H n) (hx : x ∈ Ω) : 0 ≤ L (f x) := by
  by_contra! hneg
  have hmem := Ω.isOpen.mem_nhds hx
  have hc := L.continuous.continuousAt.comp (hf.continuousOn.continuousAt hmem)
  have hs : (Ω : Set (H n)) ∩ {y | L (f y) < 0} ∈ 𝓝 x :=
    inter_mem hmem (hc (gt_mem_nhds hneg))
  obtain ⟨u,hu,hcu,hdu,hru,hux⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
  let t : TestFunction Ω ℝ ⊤ := ⟨u,hdu,hcu,hu.trans inter_subset_left⟩
  let φ : Test Ω := TestFunction.postcompCLM ofRealCLM t
  have hpos (y : H n) : 0 ≤ φ y := nonneg_iff_coeff _ |>.mpr ⟨u y,(hru (mem_range_self _)).1,rfl⟩
  have hfi := hf.continuousOn.locallyIntegrableOn (μ := μ) Ω.isOpen.measurableSet
  have h₁ := hL _ (hp φ hpos)
  rw [regular_apply μ hfi,← L.integral_comp_comm (regular_integrable μ hfi φ)] at h₁
  let g := fun y ↦ f y * φ y
  have hcont : Continuous g := (weighted f hf φ).contDiff.continuous
  have hg (y : H n) : L (g y) = u y * L (f y) := by
    change L (f y * (u y : ℂ)) = _
    rw [mul_comm,← Complex.real_smul,map_smul,smul_eq_mul]
  have h₂ : 0 < ∫ y, -L (g y) ∂μ := by
    apply integral_pos_of_integrable_nonneg_ne_zero (f := fun y ↦ -L (g y)) (x := x)
      (L.continuous.comp hcont).neg
      (L.integrable_comp (regular_integrable μ hfi φ)).neg
    · intro y
      change 0 ≤ -L (g y)
      rw [hg,neg_nonneg]
      by_cases hy : u y = 0
      · simp [hy]
      exact mul_nonpos_of_nonneg_of_nonpos (hru (mem_range_self y)).1
        (le_of_lt (hu (subset_tsupport u hy)).2)
    · rw [hg,hux,one_mul]
      exact neg_ne_zero.mpr hneg.ne
  rw [integral_neg] at h₂
  exact (not_lt_of_ge h₁) (neg_pos.mp h₂)

theorem regular_positive_iff (hf : ContDiffOn ℝ ∞ f Ω) :
    IsPositiveMeasure Ω (regular μ Ω f) ↔ ∀ x ∈ Ω, 0 ≤ f x := by
  refine ⟨fun hp x hx ↦ ?_,measure_of_nonneg μ hf.continuousOn⟩
  have hc := recover_component μ hf hp.nonneg
  exact Complex.nonneg_iff.mpr ⟨hc reCLM (fun _ h ↦ (Complex.nonneg_iff.mp h).1) x hx,
    le_antisymm (hc imCLM (fun _ h ↦ (Complex.nonneg_iff.mp h).2.le) x hx)
      (neg_nonneg.mp (hc (-imCLM) (fun _ h ↦ neg_nonneg.mpr (Complex.nonneg_iff.mp h).2.ge) x hx))⟩

end ANNS.ChapterIII.Bidegree
