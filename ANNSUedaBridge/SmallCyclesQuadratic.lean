module

public import ANNSUedaBridge.SmallCyclesUniversal

/-! # ANNS III.3.14–15, IV.7.4. All multipliers in a residual set give the quadratic Ueda examples. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


def quadratic (μ : ℂ) : ℂ[X] := X^2 + C μ * X

theorem quadratic_eval (μ w : ℂ) : value (quadratic μ) w = μ*w + w^2 := by
  simp [value,quadratic,add_comm]

theorem normalized_quadratic (μ : ℂ) : Normalized (quadratic μ) 2 μ := by
  have ht : (C μ * X).degree < ((X : ℂ[X])^2).degree :=
    degree_lt_degree (by
      rw [natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp))
  refine ⟨le_rfl,(monic_X_pow 2).add_of_left ht,?_,?_,?_⟩
  · rw [quadratic,natDegree_add_eq_left_of_degree_lt ht,natDegree_X_pow]
  · simp [quadratic]
  simp [quadratic]

theorem quadratic_germ {a : Angles} (ha : a ∈ universal) :
    ∃ G : Germ, (∀ w, G.e w = rot a*w + w^2) ∧ G.multiplier = rot a ∧
      ¬ G.Linearizable ∧ ∃ c : ℕ → ℂ, Small G.e c := by
  obtain ⟨⟨c,hc⟩,hl⟩ := universal_polynomials ha (normalized_quadratic _)
  obtain ⟨G,he,hm⟩ := (normalized_quadratic _).germ (rot_norm a)
  refine ⟨G,fun w => (congrFun he w).trans (quadratic_eval _ _),hm,
    hl G (EventuallyEq.of_eq he),c,?_⟩
  rwa [he]

end
end ANNS.ChapterIII.SmallCycles
