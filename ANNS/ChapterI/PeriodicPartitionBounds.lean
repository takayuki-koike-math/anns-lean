module

public import ANNS.ChapterI.PeriodicMultiplierBounds

/-! # The two Sobolev estimates for a finite square partition

Multiplication by each smooth weight is bounded in the derivative-integral
norm. The identity `f = sum a_i (a_i f)` proves the converse estimate.
These are proved estimates with constants independent of the section.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Classical

namespace ANNS.PeriodicBounds

variable {ι : Type*} [Fintype ι]

theorem pointEnergy_sum_le (k : ℕ) (f : ι → ℝ → ℂ) (hf : ∀ i,ContDiff ℝ ∞ (f i)) (x : ℝ) :
    pointEnergy k (fun t ↦ ∑ i,f i t) x ≤ (Fintype.card ι : ℝ)*∑ i,pointEnergy k (f i) x := by
  unfold pointEnergy
  calc
    _ ≤ ∑ m ∈ Finset.range (k+1),(Fintype.card ι : ℝ)*∑ i,‖iteratedDeriv m (f i) x‖^2 := by
      apply Finset.sum_le_sum
      intro m _
      rw [iteratedDeriv_fun_sum (fun i _ ↦ ((hf i).of_le (by simp)).contDiffAt)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        (by simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i ↦ ‖iteratedDeriv m (f i) x‖)))
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]

theorem energy_sum_le (T : ℝ) (hT : 0 ≤ T) (k : ℕ)
    (f : ι → ℝ → ℂ) (hf : ∀ i,ContDiff ℝ ∞ (f i)) :
    energy T k (fun t ↦ ∑ i,f i t) ≤ (Fintype.card ι : ℝ)*∑ i,energy T k (f i) := by
  have hs : ContDiff ℝ ∞ (fun t ↦ ∑ i,f i t) := ContDiff.sum (fun i _ ↦ hf i)
  rw [energy_eq_integral hs]
  simp_rw [energy_eq_integral (hf _)]
  rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ (pointEnergy_continuous (hf i) k).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hT
    ((pointEnergy_continuous hs k).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_finsetSum _ (fun i _ ↦ pointEnergy_continuous (hf i) k))).intervalIntegrable _ _)
    (fun x _ ↦ pointEnergy_sum_le k f hf x)

theorem squarePartition_reconstruct (a : ι → ℝ → ℂ) (hsq : ∀ x,∑ i,(a i x)^2=1)
    (f : ℝ → ℂ) : (fun x ↦ ∑ i,a i x*(a i x*f x))=f := by
  funext x
  calc
    _ = (∑ i,(a i x)^2)*f x := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    _ = _ := by rw [hsq,one_mul]

theorem squarePartition_energy_comparison (T : ℝ) (hT : 0 ≤ T) (k : ℕ)
    (a : ι → ℝ → ℂ) (ha : ∀ i,ContDiff ℝ ∞ (a i)) (hsq : ∀ x,∑ i,(a i x)^2=1) :
    ∃ c d : ℝ,0 ≤ c ∧ 0 ≤ d ∧ ∀ f : ℝ → ℂ,ContDiff ℝ ∞ f →
      (∑ i,energy T k (fun t ↦ a i t*f t)) ≤ c*energy T k f ∧
      energy T k f ≤ d*∑ i,energy T k (fun t ↦ a i t*f t) := by
  choose c hc hb using (fun i ↦ exists_energy_mul_bound T hT (ha i) k)
  let C := ∑ i,c i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ ↦ hc i)
  refine ⟨C,(Fintype.card ι : ℝ)*C,hC,by positivity,?_⟩
  intro f hf
  constructor
  · calc
      _ ≤ ∑ i,c i*energy T k f := Finset.sum_le_sum (fun i _ ↦ hb i f hf)
      _ = _ := (Finset.sum_mul _ _ _).symm
  · have hs := energy_sum_le T hT k (fun i t ↦ a i t*(a i t*f t))
      (fun i ↦ (ha i).mul ((ha i).mul hf))
    rw [squarePartition_reconstruct a hsq f] at hs
    apply hs.trans
    calc
      _ ≤ (Fintype.card ι : ℝ)*∑ i,c i*energy T k (fun t ↦ a i t*f t) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hb i _ ((ha i).mul hf))) (by positivity)
      _ ≤ (Fintype.card ι : ℝ)*∑ i,C*energy T k (fun t ↦ a i t*f t) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_univ i))
            (energy_nonneg hT k _))) (by positivity)
      _ = _ := by rw [← Finset.mul_sum,mul_assoc]

end ANNS.PeriodicBounds
