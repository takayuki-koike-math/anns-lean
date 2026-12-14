module

public import ANNS.ChapterI.OneDimensionalPartials
public import ANNS.ChapterI.PartialJetBounds
public import Mathlib.Algebra.Order.Chebyshev

/-! # Uniform derivative bounds for multiplication on a period

The constants below are obtained from compactness and the already proved
chain/product-rule bounds. No norm comparison or multiplier boundedness
is assumed as an external analytic input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Classical

namespace ANNS.PeriodicBounds
open SmoothPartials CircleStandard

theorem partial_pullback {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {m : ℕ}
    (α : MultiIndex 1 m) (x : Fin 1 → ℝ) :
    coordinatePartial (Pi.basisFun ℝ (Fin 1)) α (f ∘ coordinate) x=
      iteratedDeriv m f (coordinate x) := by
  have h := one_partial_eq_iteratedDeriv (hf.comp coordinate.contDiff) α (coordinate x)
  simpa only [Function.comp_def,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply] using h

theorem exists_derivative_mul_bound {K : Set ℝ} (hK : IsCompact K)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (m : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : ℝ → ℂ,ContDiff ℝ ∞ f → ∀ x ∈ K,∀ B : ℝ,0 ≤ B →
      (∀ q ≤ m,‖iteratedDeriv q f x‖ ≤ B) →
      ‖iteratedDeriv m (fun t ↦ a t*f t) x‖ ≤ c*B := by
  obtain ⟨c,hc,hb⟩ := PartialJetBounds.matrix_partial_bound (Pi.basisFun ℝ (Fin 1))
    isOpen_univ isOpen_univ (hK.image coordinate.symm.continuous) (subset_univ _)
    id contDiff_id.contDiffOn (fun _ _ ↦ mem_univ _)
    (fun _ : Unit ↦ a ∘ coordinate) (fun _ ↦ (ha.comp coordinate.contDiff).contDiffOn) m
  refine ⟨c,hc,?_⟩
  intro f hf x hx B hB hjet
  have H := hb (fun _ : Unit ↦ f ∘ coordinate) (fun _ ↦ (hf.comp coordinate.contDiff).contDiffOn)
    (coordinate.symm x) ⟨x,hx,rfl⟩ B hB (fun _ q hq α ↦ by
      simpa only [id_eq,partial_pullback hf,ContinuousLinearEquiv.apply_symm_apply]
        using hjet q hq) (oneIndex m)
  have he : (fun y : Fin 1 → ℝ ↦ ∑ _i : Unit,(a ∘ coordinate) y*(f ∘ coordinate) (id y))=
      (fun t ↦ a t*f t) ∘ coordinate := by funext y; simp
  rw [he,partial_pullback (ha.mul hf),ContinuousLinearEquiv.apply_symm_apply] at H
  exact H

def pointEnergy (k : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k+1),‖iteratedDeriv m f x‖^2

def energy (T : ℝ) (k : ℕ) (f : ℝ → ℂ) : ℝ :=
  ∑ m ∈ Finset.range (k+1),∫ x in 0..T,‖iteratedDeriv m f x‖^2

theorem pointEnergy_nonneg (k : ℕ) (f : ℝ → ℂ) (x : ℝ) : 0 ≤ pointEnergy k f x :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

theorem energy_nonneg {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (f : ℝ → ℂ) : 0 ≤ energy T k f :=
  Finset.sum_nonneg (fun _ _ ↦ intervalIntegral.integral_nonneg hT (fun _ _ ↦ sq_nonneg _))

theorem pointEnergy_continuous {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    Continuous (pointEnergy k f) :=
  continuous_finsetSum _ (fun m _ ↦ ((CircleOperators.iteratedDeriv_smooth hf m).continuous.norm).pow 2)

theorem energy_eq_integral {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (T : ℝ) (k : ℕ) :
    energy T k f=∫ x in 0..T,pointEnergy k f x := by
  exact (intervalIntegral.integral_finsetSum (fun m _ ↦
    (((CircleOperators.iteratedDeriv_smooth hf m).continuous.norm).pow 2).intervalIntegrable _ _)).symm

theorem exists_pointEnergy_mul_bound {K : Set ℝ} (hK : IsCompact K)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (k : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : ℝ → ℂ,ContDiff ℝ ∞ f → ∀ x ∈ K,
      pointEnergy k (fun t ↦ a t*f t) x ≤ c*pointEnergy k f x := by
  choose c hc hb using (fun m ↦ exists_derivative_mul_bound hK ha m)
  let C := ∑ m ∈ Finset.range (k+1),c m
  have hC : 0 ≤ C := Finset.sum_nonneg (fun m _ ↦ hc m)
  refine ⟨((k+1 : ℕ) : ℝ)^2*C^2,by positivity,?_⟩
  intro f hf x hx
  let S := ∑ m ∈ Finset.range (k+1),‖iteratedDeriv m f x‖
  have hS : 0 ≤ S := Finset.sum_nonneg (fun m _ ↦ norm_nonneg _)
  have hm : ∀ m ∈ Finset.range (k+1),‖iteratedDeriv m (fun t ↦ a t*f t) x‖ ≤ C*S := by
    intro m hmk
    apply (hb m f hf x hx S hS (fun q hq ↦ ?_)).trans
    · exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hc j) hmk) hS
    · exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (iteratedDeriv j f x))
        (Finset.mem_range.mpr (lt_of_le_of_lt hq (Finset.mem_range.mp hmk)))
  have hsquare : S^2 ≤ ((k+1 : ℕ) : ℝ)*pointEnergy k f x := by
    simpa only [S,pointEnergy,Finset.card_range] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range (k+1)) (f := fun m ↦ ‖iteratedDeriv m f x‖))
  calc
    pointEnergy k (fun t ↦ a t*f t) x ≤ ∑ _m ∈ Finset.range (k+1),(C*S)^2 :=
      Finset.sum_le_sum (fun m hm' ↦ pow_le_pow_left₀ (norm_nonneg _) (hm m hm') 2)
    _ = ((k+1 : ℕ) : ℝ)*C^2*S^2 := by simp; ring
    _ ≤ ((k+1 : ℕ) : ℝ)*C^2*(((k+1 : ℕ) : ℝ)*pointEnergy k f x) :=
      mul_le_mul_of_nonneg_left hsquare (by positivity)
    _ = _ := by ring

theorem exists_energy_mul_bound (T : ℝ) (hT : 0 ≤ T)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (k : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : ℝ → ℂ,ContDiff ℝ ∞ f →
      energy T k (fun t ↦ a t*f t) ≤ c*energy T k f := by
  obtain ⟨c,hc,hb⟩ := exists_pointEnergy_mul_bound isCompact_Icc ha k
  refine ⟨c,hc,?_⟩
  intro f hf
  rw [energy_eq_integral (ha.mul hf),energy_eq_integral hf,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hT
    ((pointEnergy_continuous (ha.mul hf) k).intervalIntegrable _ _)
    ((continuous_const.mul (pointEnergy_continuous hf k)).intervalIntegrable _ _)
    (fun x hx ↦ hb f hf x hx)

end ANNS.PeriodicBounds
