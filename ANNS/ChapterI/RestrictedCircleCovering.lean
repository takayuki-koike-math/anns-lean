module

public import ANNS.ChapterI.CircleWinding

/-! # The non-covering local homeomorphism in ANNS I.7.3

Restricting the normalized exponential to (0,2) is still a continuous
surjective local homeomorphism. It is not a covering: lifting one full
turn starting at 1 would have to reach the excluded endpoint 2.
-/

@[expose] public section
noncomputable section
open Set Function unitInterval

namespace ANNS.AlgebraicTopology

/-- The exact interval restriction in I.7.3. -/
def restrictedCircleCover : Ioo (0 : ℝ) 2 → Circle := fun x ↦ circleCover x.val

theorem circleCover_one : circleCover 1 = 1 := by simp [circleCover, Circle.exp_two_pi]

theorem circleCover_add_one (x : ℝ) : circleCover (x + 1) = circleCover x := by
  simp [circleCover, mul_add]

theorem restrictedCircleCover_continuous : Continuous restrictedCircleCover :=
  circleCover_covering.continuous.comp continuous_subtypeVal

/-- Every unit complex number already has a lift in (1/2,3/2]. -/
theorem restrictedCircleCover_surjective : Surjective restrictedCircleCover := by
  intro z
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  let x := Complex.arg z / (2 * Real.pi) + 1
  have hl : -(2 * Real.pi) < Complex.arg z := by
    have := Complex.neg_pi_lt_arg z
    linarith [Real.pi_pos]
  have hu : Complex.arg z < 2 * Real.pi := by
    have := Complex.arg_le_pi z
    linarith [Real.pi_pos]
  have hx : x ∈ Ioo (0 : ℝ) 2 := by
    constructor
    · have : (-1 : ℝ) < Complex.arg z / (2 * Real.pi) := (lt_div_iff₀ hp).mpr (by linarith)
      dsimp [x]
      linarith
    · have : Complex.arg z / (2 * Real.pi) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
      dsimp [x]
      linarith
  refine ⟨⟨x, hx⟩, ?_⟩
  change circleCover (Complex.arg z / (2 * Real.pi) + 1) = z
  rw [circleCover_add_one]
  unfold circleCover
  have hh : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by field_simp
  rw [hh, Circle.exp_arg]

/-- Restriction to an open interval preserves the local-homeomorphism property. -/
theorem restrictedCircleCover_localHomeomorph : IsLocalHomeomorph restrictedCircleCover :=
  circleCover_covering.isLocalHomeomorph.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- I.7.3: the interval restriction fails the covering property. -/
theorem restrictedCircleCover_not_covering : ¬ IsCoveringMap restrictedCircleCover := by
  intro hc
  let γ : C(I, Circle) := ⟨fun t ↦ circleCover (t : ℝ),
    circleCover_covering.continuous.comp continuous_subtypeVal⟩
  let e : Ioo (0 : ℝ) 2 := ⟨1, by constructor <;> norm_num⟩
  have he : γ 0 = restrictedCircleCover e := by
    change circleCover 0 = circleCover 1
    rw [circleCover_zero, circleCover_one]
  obtain ⟨Γ, hΓ, h0⟩ := hc.exists_path_lifts γ e he
  have hreal : (fun t : I ↦ (Γ t).val) = fun t : I ↦ (t : ℝ) + 1 := by
    apply circleCover_covering.eq_of_comp_eq
      (continuous_subtypeVal.comp Γ.continuous) (by fun_prop) ?_ (0 : I) ?_
    · funext t
      change circleCover (Γ t).val = circleCover ((t : ℝ) + 1)
      rw [circleCover_add_one]
      exact congrFun hΓ t
    · change (Γ 0).val = 0 + 1
      rw [h0]
      simp [e]
  have hh := (Γ 1).property.2
  have hlast := congrFun hreal (1 : I)
  change (Γ 1).val = 1 + 1 at hlast
  linarith

end ANNS.AlgebraicTopology
