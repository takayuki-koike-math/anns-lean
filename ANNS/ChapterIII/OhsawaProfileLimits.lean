module

public import ANNS.ChapterIII.OhsawaProfileBounds

/-! # ANNS III.2.192. Limits of the bounded profile, the radial exhaustion and the first derivative. -/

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

theorem log_limit : Tendsto (fun t : ℝ => Real.log (-t)) (𝓝[<] 0) atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp (f := fun t => -t)
    (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
  · have d : Tendsto (fun t => -t) (𝓝[<] (0:ℝ)) (𝓝 (-0)) :=
      (continuousAt_id (x:=(0:ℝ))).neg.continuousWithinAt
    rwa [neg_zero] at d
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    exact neg_pos.mpr ht

theorem thin_limit : ∀ᶠ t in 𝓝[<] (0:ℝ), Thin t :=
  (eventually_mem_nhdsWithin).and (log_limit.eventually (eventually_lt_atBot (-4)))

theorem profile_limit : Tendsto profile (𝓝[<] 0) (𝓝 0) := by
  unfold profile
  simpa only [ one_div, Function.comp_def] using tendsto_inv_atBot_zero.comp log_limit

theorem height_limit : Tendsto height (𝓝[<] 0) atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp log_limit)).atTop_div_const
    (by norm_num : (0:ℝ) < 4)

theorem alpha_limit : Tendsto alpha (𝓝[<] 0) atTop := by
  have p : Tendsto (fun t => (-t) * Real.log (-t)^2) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_neg_atBot_atTop.comp log_limit)).congr' ?_
      filter_upwards [thin_limit] with t ht
      simp only [Function.comp_apply,neg_neg,neg_sq,Real.exp_log (neg_pos.mpr ht.1),mul_comm]
    · filter_upwards [thin_limit] with t ht
      exact mul_pos (neg_pos.mpr ht.1) (sq_pos_of_ne_zero ht.ne)
  refine (tendsto_inv_nhdsGT_zero.comp p).congr (fun t => ?_)
  simp only [Function.comp_apply,alpha,neg_mul,inv_neg,neg_div,one_div]

end ANNS.ChapterIII.Ohsawa.Hartogs


