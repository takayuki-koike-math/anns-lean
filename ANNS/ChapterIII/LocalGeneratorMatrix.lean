module

public import ANNS.ChapterIII.LogSystemBounds

/-! # ANNS III.2.104. Holomorphic change matrices from inclusion of the two stalk ideals -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder Poles
open scoped ENat Weierstrass
variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] {k m : ℕ} {f : E → ℂ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {g : ι → E → ℂ} {p : κ → E → ℂ}

omit [FiniteDimensional ℂ E] in
theorem row_of_span (hf : AnalyticAt ℂ f x) (hp : ∀ j,AnalyticAt ℂ (p j) x)
    (he : Oka.germAt f x hf ∈ Ideal.span (range (fun j ↦ Oka.germAt (p j) x (hp j)))) :
    ∃ A : κ → E → ℂ,(∀ j,AnalyticAt ℂ (A j) x) ∧
      ∀ᶠ y in 𝓝 x, f y = ∑ j,A j y * p j y := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
  choose A hA ha using fun j ↦ Oka.exists_germAt_representative (c j) x
  let H := fun j y ↦ A j y * p j y
  have hh (j) : AnalyticAt ℂ (H j) x := (hA j).mul (hp j)
  have hs : AnalyticAt ℂ (fun y ↦ ∑ j,H j y) x :=
    Finset.analyticAt_fun_sum _ (f := H) fun j _ ↦ hh j
  refine ⟨A,hA,(Oka.germAt_eq_iff hf hs).mp ?_⟩
  rw [Oka.germAt_sum H x hh hs,← hc]
  apply Finset.sum_congr rfl
  intro j _
  symm
  exact (Oka.germAt_mul (A j) (p j) x (hA j) (hp j)).trans (by rw [ha])

omit [FiniteDimensional ℂ E] in
theorem matrix_of_span (hg : ∀ i,AnalyticAt ℂ (g i) x) (hp : ∀ j,AnalyticAt ℂ (p j) x)
    (he : Ideal.span (range (fun i ↦ Oka.germAt (g i) x (hg i))) ≤
      Ideal.span (range (fun j ↦ Oka.germAt (p j) x (hp j)))) :
    ∃ A : ι → κ → E → ℂ,(∀ i j,AnalyticAt ℂ (A i j) x) ∧
      ∀ᶠ y in 𝓝 x,∀ i,g i y = ∑ j,A i j y * p j y := by
  choose A hA ha using fun i ↦ row_of_span (hg i) hp
    (he (Ideal.subset_span (mem_range_self i)))
  exact ⟨A,hA,eventually_all.mpr ha⟩

theorem row_estimate (a v : κ → ℂ) :
    ‖∑ j,a j * v j‖ ^ 2 ≤ sumSq a * sumSq v := by
  have he : ‖∑ j,a j * v j‖ ≤ ∑ j,‖a j‖ * ‖v j‖ := by
    simpa only [norm_mul] using norm_sum_le (s := Finset.univ) (fun j ↦ a j * v j)
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖a j‖) (fun j ↦ ‖v j‖))

theorem matrix_estimate {v : ι → ℂ} {u : κ → ℂ} {A : ι → κ → ℂ}
    (he : ∀ i,v i = ∑ j,A i j * u j) :
    sumSq v ≤ (∑ i,sumSq (A i)) * sumSq u := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [he]
  exact row_estimate _ _

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
