module

public import ANNS.ChapterIII.MetricOrder

/-! # ANNS III.1.9. The Euclidean error used in formula (98) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

def radiusSq (z : H n) : ℝ := ∑ i, ‖z i‖ ^ 2

theorem radius_bounds (z : H n) : ‖z‖ ^ 2 ≤ radiusSq z ∧ radiusSq z ≤ n * ‖z‖ ^ 2 := by
  have hs : 0 ≤ radiusSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · apply (Real.le_sqrt (norm_nonneg _) hs).mp
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    apply (Real.le_sqrt (norm_nonneg _) hs).mpr
    exact Finset.single_le_sum (f := fun j ↦ ‖z j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  · calc
      radiusSq z ≤ ∑ _i : Fin n, ‖z‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _
      _ = _ := by simp

theorem quadratic_euclidean {f : H n → ℂ} {c : ℂ} :
    QuadraticOrder f c ↔ (fun z ↦ f z - c) =O[𝓝 0] radiusSq := by
  constructor
  · intro ho
    refine (show (fun z ↦ f z - c) =O[𝓝 0] fun z ↦ ‖z‖ ^ 2 from ho).trans
      (isBigO_iff.mpr ⟨1,Eventually.of_forall fun z ↦ ?_⟩)
    simpa [Real.norm_eq_abs,abs_of_nonneg ((sq_nonneg _).trans (radius_bounds z).1)] using
      (radius_bounds z).1
  · intro ho
    refine ho.trans (isBigO_iff.mpr ⟨n,Eventually.of_forall fun z ↦ ?_⟩)
    simpa [Real.norm_eq_abs,abs_of_nonneg ((sq_nonneg _).trans (radius_bounds z).1)] using
      (radius_bounds z).2

def Formula98 (a : H n → Mat n) : Prop :=
  ∀ i j, (fun z ↦ a z i j - if i = j then 1 else 0) =O[𝓝 0] radiusSq

theorem formula_98 : Formula98 a ↔ NormalAtZero a := by
  simp only [Formula98,NormalAtZero,quadratic_euclidean,Matrix.one_apply]

end ANNS.ChapterIII.NormalCoordinates
