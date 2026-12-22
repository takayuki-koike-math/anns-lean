module

public import ANNS.ChapterIII.CircleNoCollapse

/-! # Denjoy's theorem (ANNS III.3.3)

The regularity assumptions use the real coordinate in turns. The lift of g
is determined by the images of triples. The inverse lift is only required to
be differentiable. Return times are the actual continued-fraction denominators
of the representative in (0,1) of the rotation class.
-/

@[expose] public section

open Filter Function Topology

namespace ANNS.ChapterIII.Dynamics

open Convergents

private theorem difference_int {α β : ℝ}
    (h : (α : AddCircle (1:ℝ)) = (β : AddCircle (1:ℝ))) :
    ∃ k : ℤ, α = β + k := by
  have hz : ((α-β : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub,h,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  simp only [zsmul_eq_mul, mul_one] at hk
  exact ⟨k,by linarith⟩

theorem irrational_turn {θ : ℝ} (hθ : Irrational θ) :
    Irrational (turn (θ : AddCircle (1:ℝ))) ∧
    turn (θ : AddCircle (1:ℝ)) ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨k,hk⟩ := difference_int (coe_turn (θ : AddCircle (1:ℝ))).symm
  have hi : Irrational (turn (θ : AddCircle (1:ℝ))) := by
    rw [show turn (θ : AddCircle (1:ℝ)) = θ - k by linarith]
    exact hθ.sub_intCast _
  exact ⟨hi,lt_of_le_of_ne (turn_nonneg _) hi.ne_zero.symm, turn_lt_one _⟩

theorem denjoy_conjugate {g : Circle ≃ₜ Circle} (hg : PreservesUnitOrientation g)
    (hf : ContDiff ℝ 2 (unitOrientationLift hg : CircleDeg1Lift))
    (hi : Differentiable ℝ (↑(unitOrientationLift hg)⁻¹ : CircleDeg1Lift))
    {θ : ℝ} (hθ : Irrational θ) (hr : unitRotationNumber hg = (θ : AddCircle (1:ℝ))) :
    ∃ η : Circle ≃ₜ Circle, PreservesUnitOrientation η ∧
      ∀ z, g (η z) = η (Circle.exp (2 * Real.pi * θ) * z) := by
  let F := unitOrientationLift hg
  have hr' : rotationClass F = (θ : AddCircle (1:ℝ)) := hr
  obtain ⟨H,_,_,hu,hs⟩ := real_semiconjugacy (f := F) (irrational_of_rotationClass hθ hr')
  obtain ⟨ht,ht'⟩ := irrational_turn hθ
  obtain ⟨k,hk⟩ := difference_int (α := (F : CircleDeg1Lift).translationNumber)
    (hr'.trans (coe_turn _).symm)
  have hstrict := Denjoy.no_collapsed_interval F hf hi ht ht' k (by intro x; rw [← hk]; exact hs x)
  let V := (CircleDeg1Lift.isUnit_iff_bijective.mpr (show Bijective H from
    ⟨hstrict.injective,hu⟩)).unit
  have hsem := unitCircleMap_semiconjugacy hr' hs
  rw [show unitCircleMap F = g from unitOrientationLift_projects hg] at hsem
  refine ⟨unitCircleHomeomorph V⁻¹, unitCircleHomeomorph_positive _, ?_⟩
  intro z
  apply (unitCircleHomeomorph V).injective
  change unitCircleMap V (g (unitCircleMap (↑V⁻¹) z)) =
    unitCircleMap V (unitCircleMap (↑V⁻¹) (Circle.exp (2 * Real.pi * θ) * z))
  change Semiconj (unitCircleMap V) g _ at hsem
  rw [hsem, unitCircleMap_inv_apply, unitCircleMap_inv_apply]

theorem iterate_conjugate {g : Circle → Circle} {η : Circle ≃ₜ Circle} {θ : ℝ}
    (hη : ∀ z, g (η z) = η (Circle.exp (2 * Real.pi * θ) * z))
    (n : ℕ) (z : AddCircle (1:ℝ)) :
    g^[n] (η (unitCircleEquiv z)) = η (unitCircleEquiv (z + n • (θ : AddCircle (1:ℝ)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,hη,add_nsmul,one_nsmul,← add_assoc]
    have he (w : AddCircle (1:ℝ)) :
        unitCircleEquiv (w + (θ : AddCircle (1:ℝ))) =
          Circle.exp (2 * Real.pi * θ) * unitCircleEquiv w := by
      rw [← coe_turn w, add_comm, ← AddCircle.coe_add, unitCircleEquiv_coe, unitCircleEquiv_coe,
        mul_add, Circle.exp_add]
    rw [he]

/-- Uniform return under any topological conjugacy to the irrational rotation. -/
theorem denjoy_uniform_return {g : Circle → Circle} {η : Circle ≃ₜ Circle} {θ : ℝ}
    (hθ : Irrational θ)
    (hη : ∀ z, g (η z) = η (Circle.exp (2 * Real.pi * θ) * z)) :
    TendstoUniformly (fun n => g^[den (turn (θ : AddCircle (1:ℝ))) n]) id atTop := by
  let α := turn (θ : AddCircle (1:ℝ))
  obtain ⟨ha,ha'⟩ := irrational_turn hθ
  have hu := CompactSpace.uniformContinuous_of_continuous (η.continuous.comp unitCircleEquiv.continuous)
  refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
  obtain ⟨δ,hδ,hε'⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  have he := (tendsto_zero_iff_abs_tendsto_zero _).mp (error_tendsto ha ha')
  filter_upwards [he.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with n hn h1
  intro x
  obtain ⟨z,rfl⟩ := (η.surjective.comp unitCircleEquiv.surjective) x
  change dist (η (unitCircleEquiv z)) (g^[den α n] (η (unitCircleEquiv z))) < ε
  rw [iterate_conjugate hη]
  apply hε'
  rw [dist_eq_norm, show z - (z + den α n • (θ : AddCircle (1:ℝ))) = -(den α n • (θ : AddCircle (1:ℝ))) by abel, norm_neg,
    ← show (α : AddCircle (1:ℝ)) = (θ : AddCircle (1:ℝ)) from coe_turn _,
    return_norm ha ha' h1]
  exact hn

/-- ANNS Lemma III.3.3. The C² hypothesis and differentiability of the
inverse are expressed in the local coordinate of the canonical real lift. -/
theorem lemma_3_3 {g : Circle ≃ₜ Circle} (hg : PreservesUnitOrientation g)
    (hf : ContDiff ℝ 2 (unitOrientationLift hg : CircleDeg1Lift))
    (hi : Differentiable ℝ (↑(unitOrientationLift hg)⁻¹ : CircleDeg1Lift))
    {θ : ℝ} (hθ : Irrational θ) (hr : unitRotationNumber hg = (θ : AddCircle (1:ℝ))) :
    (∃ η : Circle ≃ₜ Circle, PreservesUnitOrientation η ∧
      ∀ z, g (η z) = η (Circle.exp (2 * Real.pi * θ) * z)) ∧
    TendstoUniformly (fun n => (g : Circle → Circle)^[den (turn (θ : AddCircle (1:ℝ))) n]) id atTop := by
  obtain ⟨η,hpos,hη⟩ := denjoy_conjugate hg hf hi hθ hr
  exact ⟨⟨η,hpos,hη⟩,denjoy_uniform_return hθ hη⟩

end ANNS.ChapterIII.Dynamics
