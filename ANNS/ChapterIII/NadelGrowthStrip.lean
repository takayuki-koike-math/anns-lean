module

public import ANNS.ChapterI.ConvexMajorants
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # ANNS III.2.135. Unit strips and a summable estimate for the damped mass -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.Multiplier.Growth

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {ρ : X → ℝ} {f g : X → ℝ} {χ : ℝ → ℝ}

def strip (ρ : X → ℝ) (n : ℕ) : Set X :=
  ρ ⁻¹' Ico (n : ℝ) (n+1)

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem cover (hp : ∀ x, 1 ≤ ρ x) : (⋃ n : ℕ, strip ρ (n+1)) = univ := by
  refine eq_univ_of_forall fun x => ?_
  let n := ⌊ρ x⌋₊
  have h : 1 ≤ n := by
    apply Nat.le_floor
    simpa using hp x
  apply mem_iUnion.mpr
  refine ⟨n-1,?_⟩
  rw [Nat.sub_add_cancel h]
  exact ⟨Nat.floor_le (zero_le_one.trans (hp x)),Nat.lt_floor_add_one _⟩

omit [BorelSpace X] in
theorem integrable_strip (hf : LocallyIntegrable f μ)
    (hk : ∀ c : ℝ, IsCompact (closure {x | ρ x < c})) (n : ℕ) :
    IntegrableOn f (strip ρ n) μ :=
  (hf.integrableOn_isCompact (hk (n+1))).mono_set fun _ hx => subset_closure hx.2

theorem limit_strip {t a n : ℝ} (ht : t+n ≤ a) :
    Real.exp (-a) * t ≤ Real.exp (-n) := by
  calc
    _ ≤ Real.exp (-a) * Real.exp t :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
    _ = Real.exp (-a+t) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

structure Shape (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  first : ∀ t, 0 < deriv χ t
  second : ∀ t, 0 < deriv (deriv χ) t

theorem Shape.monotone (h : Shape χ) : Monotone χ :=
  (strictMono_of_deriv_pos h.first).monotone

theorem bound_strip (hρ : Continuous ρ) (hχ : Shape χ) (n : ℕ) :
    ∀ᵐ x ∂μ.restrict (strip ρ n), ‖Real.exp (-χ (ρ x))‖ ≤ Real.exp (-χ n) := by
  filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ico.preimage hρ.measurable)]
    with x hx
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (neg_le_neg (hχ.monotone hx.1))

theorem local_strip (hρ : Continuous ρ) (hχ : Shape χ) (n : ℕ)
    (hf : IntegrableOn f (strip ρ n) μ) :
    IntegrableOn (fun x => Real.exp (-χ (ρ x)) * f x) (strip ρ n) μ :=
  Integrable.bdd_mul hf ((hχ.smooth.continuous.comp hρ).neg.rexp.aestronglyMeasurable)
    (bound_strip hρ hχ n)

end ANNS.ChapterIII.ComplexGeometry.Multiplier.Growth
