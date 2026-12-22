module

public import ANNS.ChapterIII.RegularScaledBump

/-! # ANNS III.2.96. First derivative estimate for a finite product of bounded factors. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterIII ComplexTangent ComplexGeometry Metric Set Filter Function
open scoped Topology ContDiff Manifold
variable {n k : ℕ} {c x : H n} {r : ℝ}
variable {ι : Type}

/-- Simultaneous bound for the value and the first derivative of the
complement of a finite product. There is no dependence on the number of
overlaps. -/
theorem product_bound (g : ι → H n → ℂ) (x : H n)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hn : ∀ i, ‖g i x‖ ≤ 1) (s : Finset ι) :
    ‖1 - (∏ i ∈ s, g i) x‖ + ‖fderiv ℝ (∏ i ∈ s, g i) x‖ ≤
      ∑ i ∈ s, (‖1 - g i x‖ + ‖fderiv ℝ (g i) x‖) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : (1 : H n → ℂ) = fun _ => 1 := rfl
    simp only [Finset.prod_empty,he,sub_self,norm_zero,fderiv_const_apply,add_zero,Finset.sum_empty,le_refl]
  | @insert i s hi ih =>
    let G := ∏ j ∈ s, g j
    have hs : ContDiff ℝ ∞ G := contDiff_prod' (fun j _ => hg j)
    have h1 : ‖G x‖ ≤ 1 := by
      unfold G
      clear ih G hs
      clear hi
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j t hj ht =>
        rw [Finset.prod_insert hj,Pi.mul_apply,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hn j)).trans ht
    have hv : ‖1 - g i x * G x‖ ≤ ‖1 - g i x‖ + ‖1 - G x‖ := by
      have he : 1 - g i x * G x = (1 - g i x) + g i x * (1 - G x) := by ring
      rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (hn i))
    have hd : ‖fderiv ℝ (g i * G) x‖ ≤ ‖fderiv ℝ G x‖ + ‖fderiv ℝ (g i) x‖ := by
      rw [fderiv_mul ((hg i).differentiable (by simp) _) (hs.differentiable (by simp) _)]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hn i))
        (mul_le_of_le_one_left (norm_nonneg _) h1)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Pi.mul_apply]
    refine (add_le_add hv hd).trans ?_
    dsimp only [G] at *
    linarith

/-- Inverse radius on the double ball and zero elsewhere. -/
def penalty (c : H n) (r : ℝ) (x : H n) : ℝ :=
  if x ∈ closedBall c (2*r) then r⁻¹ else 0

theorem penalty_nonneg (hr : 0 < r) (c x : H n) : 0 ≤ penalty c r x :=
  by unfold penalty; split <;> positivity

theorem penalty_bound {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ z : H n, ‖fderiv ℝ outsideUnit z‖ ≤ C) (hr : 0 < r) (hs : r ≤ 1)
    (c x : H n) :
    ‖1 - screen c r x‖ + ‖fderiv ℝ (screen c r) x‖ ≤ (2+C) * penalty c r x := by
  by_cases hx : x ∈ closedBall c (2*r)
  · rw [penalty,ite_eq_left hx,add_mul]
    refine add_le_add ?_ (screen_bound hc hb hr _)
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    have hi : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hs
    linarith [screen_norm c r x]
  have he := screen_one hr hx
  rw [penalty,ite_eq_right hx,he.fderiv_eq,he.eq_of_nhds,fderiv_const_apply]
  simp

end ANNS.ChapterIII.RegularIntegration


