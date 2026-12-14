module

public import ANNS.ChapterI.GreeneTestInverse

/-! # Algebraic notation for real L² classes and the corresponding test functionals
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

open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

/-- Any extension beyond the square-integrable functions gives the same
evaluations on all compact smooth tests. -/
theorem lp_extension (μ : Measure X) :
    ∃ J : (X → ℝ) →ₗ[ℝ] Lp ℝ 2 μ,∀ f : X → ℝ,∀ hf : MemLp f 2 μ,J f = hf.toLp f := by
  let S : Submodule ℝ (X → ℝ) :=
    { carrier := {f | MemLp f 2 μ}
      add_mem' := fun {_ _} hf hg ↦ MemLp.add hf hg
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ h ↦ MemLp.const_smul h c }
  let J : S →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun f := MemLp.toLp f.val f.property
      map_add' f g := MemLp.toLp_add f.property g.property
      map_smul' c f := MemLp.toLp_const_smul c f.property }
  obtain ⟨L,h⟩ := J.exists_extend
  exact ⟨L,fun f hf ↦ LinearMap.congr_fun h ⟨f,hf⟩⟩

def ltwo (μ : Measure X) := (lp_extension μ).choose

theorem ltwo_eq (hf : MemLp f 2 μ) : ltwo μ f = hf.toLp f :=
  (lp_extension μ).choose_spec f hf

theorem ltwo_ae (hf : MemLp f 2 μ) : (ltwo μ f : X → ℝ) =ᵐ[μ] f := by
  rw [ltwo_eq hf]
  exact hf.coeFn_toLp

theorem ltwo_congr (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h : f =ᵐ[μ] g) :
    ltwo μ f = ltwo μ g := by rw [ltwo_eq hf,ltwo_eq hg]; exact hf.toLp_congr hg h

theorem inner_ltwo (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪ltwo μ f,ltwo μ g⟫ = ∫ y,f y * g y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ltwo_ae hf,ltwo_ae hg] with y hy hy'
  rw [hy,hy']
  simp [mul_comm]

theorem ltwo_sq (hf : MemLp f 2 μ) : ‖ltwo μ f‖ ^ 2 = ∫ y,(f y)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,inner_ltwo hf hf]
  simp only [sq]

theorem ltwo_bound (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {c : ℝ}
    (h : ∀ y,|f y| ≤ c * |g y|) : ‖ltwo μ f‖ ≤ c * ‖ltwo μ g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ltwo_ae hf,ltwo_ae hg] with y hy hy'
  rw [hy,hy',Real.norm_eq_abs,Real.norm_eq_abs]
  exact h y

def charge (μ : Measure X) (u : Lp ℝ 2 μ) : Functional X :=
  (innerSL ℝ u).toLinearMap.comp (ltwo μ)

theorem charge_eq (u : Lp ℝ 2 μ) (f : X → ℝ) : charge μ u f = ⟪u,ltwo μ f⟫ := rfl

theorem charge_lt (u : Lp ℝ 2 μ) (hf : MemLp f 2 μ) :
    charge μ u f = ∫ y,u y * f y ∂μ := by
  rw [charge_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ltwo_ae hf] with y hy
  rw [hy]
  simp [mul_comm]

theorem charge_bound (u : Lp ℝ 2 μ) (K : Set X) (hk : MeasurableSet K) (hc : μ K ≠ ⊤)
    (hf : MemLp f 2 μ) (hs : support f ⊆ K) {c : ℝ} (_hp : 0 ≤ c)
    (h : ∀ y,|f y| ≤ c) :
    |charge μ u f| ≤ (‖u‖ * ‖ltwo μ (K.indicator (fun _ ↦ (1 : ℝ)))‖) * c := by
  have ht : MemLp (K.indicator (fun _ ↦ (1 : ℝ))) 2 μ :=
    memLp_indicator_const 2 hk.nullMeasurableSet (1 : ℝ) (Or.inr hc)
  rw [charge_eq]
  apply (abs_real_inner_le_norm _ _).trans
  rw [mul_right_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left (ltwo_bound hf ht ?_) (norm_nonneg _)
  intro y
  by_cases hy : y ∈ K
  · simpa [hy] using h y
  · simp [hy,show f y = 0 from notMem_support.mp (fun hz ↦ hy (hs hz))]

theorem lp_order_zero {n : ℕ} (U : Set (Chart n)) (u : Lp ℝ 2 (volume : Measure (Chart n))) :
    OrderZero U (charge volume u) := by
  intro K _ hk
  refine ⟨_,mul_nonneg (norm_nonneg u)
    (norm_nonneg (ltwo volume (K.indicator (fun _ ↦ (1 : ℝ))))),?_⟩
  intro f hf hs _ hp hb
  exact charge_bound u K hk.measurableSet hk.measure_lt_top.ne
    (hf.continuous.memLp_of_hasCompactSupport (hk.of_isClosed_subset (isClosed_tsupport _) hs))
    ((subset_tsupport _).trans hs) hp hb

end ANNS.GreeneWu
