module

public import ANNS.ChapterIII.OhsawaProfile

/-! # ANNS III.2.192. Absorption, positivity and control of the radial derivative in (226). -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}

theorem alpha_pos (h : Thin t) : 0 < alpha t :=
  div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos h.1 (sq_pos_of_ne_zero h.ne))

theorem log_square (h : Thin t) : 16 < Real.log (-t)^2 := by
  nlinarith [h.2]

theorem alpha_delta (h : Thin t) : alpha t * (-t) ≤ 1 := by
  have u := h.1.ne
  have w := h.ne
  rw [show alpha t * (-t) = 1 / Real.log (-t)^2 by unfold alpha;field_simp]
  rw [div_le_iff₀ (sq_pos_of_ne_zero h.ne)]
  linarith [log_square h]

theorem beta_factor (h : Thin t) : (1:ℝ)/2 ≤ 1 + 2 / Real.log (-t) := by
  rw [← sub_le_iff_le_add',le_div_iff_of_neg h.negative]
  linarith [h.2]

theorem beta_pos (h : Thin t) : 0 < beta t :=
  div_pos ((by norm_num : (0:ℝ) < 1/2).trans_le (beta_factor h))
    (sq_pos_of_ne_zero (mul_ne_zero h.1.ne h.ne))

theorem profile_neg (h : Thin t) : profile t < 0 :=
  div_neg_of_pos_of_neg one_pos h.negative

theorem profile_bound (h : Thin t) : -1 ≤ profile t := by
  rw [profile,le_div_iff_of_neg h.negative]
  linarith [h.2]

theorem beta_lower (h : Thin t) :
    alpha t ^ 2 + 4 * deriv height t ^ 2 ≤ beta t := by
  rw [(height_diff h).deriv,beta,le_div_iff₀ (sq_pos_of_ne_zero (mul_ne_zero h.1.ne h.ne))]
  have u := h.1.ne
  have w := h.ne
  convert LE.le.trans (b := (1:ℝ)/2) (a := 1 / Real.log (-t)^2 + 1 / 4)
    (by
      rw [← le_sub_iff_add_le,div_le_iff₀ (sq_pos_of_ne_zero w)]
      linarith [log_square h]) (beta_factor h) using 1
  unfold alpha
  field_simp

theorem formula_226 (d : ContDiffAt ℝ 2 f z) (h : Thin (f z)) :
    Strict.matrix (profile ∘ f) z =
      alpha (f z) • Strict.matrix f z + beta (f z) • rankOne f z := by
  rw [scalar_matrix d ((profile_smooth h).of_le (by simp)),profile_second h,(profile_diff h).deriv]

end ANNS.ChapterIII.Ohsawa.Hartogs

