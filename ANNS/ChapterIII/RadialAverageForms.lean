module

public import ANNS.ChapterIII.RadialDifferentiation
public import ANNS.ChapterIII.InsertionDegree

/-! # ANNS III.2.22. Averaging scalar coefficients in every degree -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

namespace Radial
open ExteriorAlgebra

open MeasureTheory
variable {b : H n} (h : StarConvex ℝ b (U : Set (H n)))

def average (k : ℕ) : Module.End ℂ (Local U) :=
  TensorProduct.map (mean h k) LinearMap.id

theorem average_pure (k : ℕ) (a : Scalar U) (v : Alg n) :
    average h k (a ⊗ₜ[ℂ] v) = mean h k a ⊗ₜ[ℂ] v := rfl

theorem average_total (k : ℕ) {v : Local U} (hv : v ∈ totalDegree U l) :
    average h k v ∈ totalDegree U l := by
  rw [total_eq] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem _ h₀ =>
    obtain ⟨a,u,rfl⟩ := h₀
    exact Submodule.subset_span ⟨mean h k a,u,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h₀ => rw [map_smul]; exact Submodule.smul_mem _ _ h₀

theorem average_d (k : ℕ) (v : Local U) :
    d (direction U) (average h k v) = average h (k+1) (d (direction U) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a w => simp only [average_pure,exterior,map_sum,diff_mean]
  | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add,map_add]

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
