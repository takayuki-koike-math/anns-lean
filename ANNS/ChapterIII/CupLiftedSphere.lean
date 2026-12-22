module

public import ANNS.ChapterIII.CupNetLimit

/-! # Spherical lifted configurations and two empty spheres

On a sphere centered at the origin, the last coordinate of the lift is
constant. Two different spheres are compared using the difference of
their squared distances minus the respective squared radii.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

open scoped Classical

namespace ANNS.ChapterIII.IntersectionCup.NetPacking
open Figure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : ℕ} {r R : ℝ} {J : Type*} [Fintype J]

/-- A relation with zero total coefficient among points on the sphere is
already a relation among their lifts. -/
theorem coeff_zero_of_spherical_lift {u : J → E} (hn : ∀ j, ‖u j‖ = r)
    (hl : LinearIndependent ℝ (fun j => lift (u j)))
    (c : J → ℝ) (hc : ∑ j, c j = 0) (hu : ∑ j, c j • u j = 0) :
    ∀ j, c j = 0 := by
  apply Fintype.linearIndependent_iff.mp hl c
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sum,Prod.smul_fst,lift,smul_eq_mul,mul_one,hc,Prod.fst_zero]
  · simp only [Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,lift,hu,
      Prod.snd_zero,Prod.fst_zero]
  · simp only [Prod.snd_sum,Prod.smul_snd,lift,smul_eq_mul,hn,← Finset.sum_mul,hc,
      zero_mul,Prod.snd_zero]

theorem linearIndependent_sphere_differences {u : Fin (p+1) → E} (hn : ∀ j, ‖u j‖ = r)
    (hl : LinearIndependent ℝ (fun j => lift (u j))) :
    LinearIndependent ℝ (fun j : Fin p => u j.succ - u 0) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let d : Fin (p+1) → ℝ := Fin.cons (-(∑ k, c k)) c
  have hd : ∑ k, d k = 0 := by simp [Fin.sum_univ_succ,d]
  have hu : ∑ k, d k • u k = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [d,Fin.cons_zero,Fin.cons_succ,neg_smul]
    rw [add_comm]
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul] at hc
    rw [sub_eq_add_neg] at hc
    exact hc
  exact coeff_zero_of_spherical_lift hn hl d hd hu j.succ

/-- The differences lie in the image of the projection. No idempotence is
needed beyond the hypothesis that the specified vectors are fixed. -/
theorem not_linearIndependent_lift_of_rank [FiniteDimensional ℝ E]
    {v : Fin (p+2) → E} (hn : ∀ j, ‖v j‖ = r)
    (D : E →L[ℝ] E) (hfix : ∀ j, D (v j) = v j)
    (hrank : Module.finrank ℝ (LinearMap.range D.toLinearMap) ≤ p) :
    ¬ LinearIndependent ℝ (fun j => lift (v j)) := by
  intro hl
  have hi := linearIndependent_sphere_differences (p := p+1) hn hl
  let W := LinearMap.range D.toLinearMap
  let w : Fin (p+1) → W := fun j => ⟨v j.succ - v 0, v j.succ - v 0, by
    change D (v j.succ - v 0) = v j.succ - v 0
    rw [map_sub,hfix,hfix]⟩
  have hw : LinearIndependent ℝ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp hi c
    have he := congrArg W.subtype hc
    simp only [map_sum,map_smul,map_zero] at he
    exact he
  have h := hw.fintype_card_le_finrank.trans hrank
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self p h

/-- The converse coefficient criterion, which works without a sphere. -/
theorem coeff_zero_of_differences {u : Fin (p+1) → E}
    (hi : LinearIndependent ℝ (fun j : Fin p => u j.succ - u 0))
    (c : Fin (p+1) → ℝ) (hc : ∑ j, c j = 0) (hu : ∑ j, c j • u j = 0) :
    ∀ j, c j = 0 := by
  have h : ∑ j, c j • (u j - u 0) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hu,hc,zero_smul,sub_zero]
  rw [Fin.sum_univ_succ,sub_self,smul_zero,zero_add] at h
  have ht := Fintype.linearIndependent_iff.mp hi (fun j => c j.succ) h
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ] at hc
    simpa only [ht,Finset.sum_const_zero,add_zero] using hc
  | succ j => exact ht j

/-- The two quadratic terms in the point cancel. -/
def sphereDifference (a b : E) (r R : ℝ) (z : E) : ℝ :=
  (‖z - a‖^2 - r^2) - (‖z - b‖^2 - R^2)

theorem sphereDifference_eq (a b : E) (r R : ℝ) (z : E) :
    sphereDifference a b r R z = inner ℝ z (b - a) + inner ℝ (b - a) z +
      ((‖a‖^2 - r^2) - (‖b‖^2 - R^2)) := by
  unfold sphereDifference
  rw [← real_inner_self_eq_norm_sq (z - a),← real_inner_self_eq_norm_sq (z - b)]
  simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq]
  ring

theorem sum_sphereDifference (a b : E) (r R : ℝ) (c : J → ℝ) (u : J → E) :
    (∑ i, c i * sphereDifference a b r R (u i)) =
      inner ℝ (∑ i, c i • u i) (b - a) + inner ℝ (b - a) (∑ i, c i • u i) +
        (∑ i, c i) * ((‖a‖^2 - r^2) - (‖b‖^2 - R^2)) := by
  simp only [sphereDifference_eq,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,mul_add,Finset.sum_add_distrib,Finset.sum_mul]

/-- On the first sphere a negative coefficient is allowed precisely where
the vertex also lies on the second sphere. The second family carries no
weight on the intersection. -/
theorem coeff_zero_two_spheres {u v : Fin (p+1) → E} {a b : E}
    {c d : Fin (p+1) → ℝ}
    (hua : ∀ i, ‖u i - a‖ = r) (hva : ∀ j, r ≤ ‖v j - a‖)
    (hub : ∀ i, R ≤ ‖u i - b‖) (hvb : ∀ j, ‖v j - b‖ = R)
    (htie : ∀ j, ‖v j - a‖ = r → d j = 0) (hd : ∀ j, 0 ≤ d j)
    (hsum : ∑ i, c i = ∑ j, d j) (hvec : ∑ i, c i • u i = ∑ j, d j • v j)
    (hc : ∀ i, ‖u i - b‖ = R ∨ 0 ≤ c i)
    (hi : LinearIndependent ℝ (fun i : Fin p => u i.succ - u 0)) :
    (∀ i, c i = 0) ∧ (∀ j, d j = 0) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans_eq (hua 0)
  have hR : 0 ≤ R := (norm_nonneg _).trans_eq (hvb 0)
  have hn : (∑ j, d j * sphereDifference a b r R (v j)) ≤ 0 := by
    rw [sum_sphereDifference,← hsum,← hvec,← sum_sphereDifference]
    apply Finset.sum_nonpos
    intro i _
    rcases hc i with h | h
    · simp [sphereDifference,hua i,h]
    · apply mul_nonpos_of_nonneg_of_nonpos h
      rw [sphereDifference,hua]
      nlinarith [hub i]
  have hp (j : Fin (p+1)) : 0 ≤ d j * sphereDifference a b r R (v j) := by
    apply mul_nonneg (hd j)
    rw [sphereDifference,hvb]
    nlinarith [hva j]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun j _ => hp j)).mp
    (le_antisymm hn (Finset.sum_nonneg (fun j _ => hp j)))
  have hd0 (j) : d j = 0 := by
    rcases mul_eq_zero.mp (hz j (Finset.mem_univ _)) with h | h
    · exact h
    · apply htie j
      rw [sphereDifference,hvb] at h
      nlinarith [hva j]
  refine ⟨coeff_zero_of_differences hi c ?_ ?_,hd0⟩
  · simpa only [hd0,Finset.sum_const_zero] using hsum
  · simpa only [hd0,zero_smul,Finset.sum_const_zero] using hvec

end ANNS.ChapterIII.IntersectionCup.NetPacking
