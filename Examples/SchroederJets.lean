import ANNSUedaBridge.SchroederLiftingCriterion

/-! ANNS v1.2, IV.8.11, pp. 677–678.
These examples use only the library and its public entry point. -/

open ANNS.ChapterIII.Dynamics.Schroeder ANNS.ChapterIV.Conjugacy
open Asymptotics
open scoped Topology
noncomputable section
namespace JetExamples

variable {n : ℕ} {f h : ℂ → ℂ} {l r b : ℂ} {u : Jet n}

/-- Start with the given germ and the coefficient in (318). -/
example (hn : 2 ≤ n) (hl : l ≠ 0)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hd : deriv f 0 = l)
    (hh : AnalyticAt ℂ h 0) (hz : h 0 = 0) (ht : deriv h 0 = 1)
    (hr : Order (n+1) (fun z => f (h z) - h (l*z) - r*z^n)) :
    obstruction l n r = 0 ↔ ∃ g, LiftOf n h g ∧ Solves f l g (n+1) :=
  (proposition_8_11_germ hn hl hf h0 hd hh hz ht hr).2.1

/-- Start with the prescribed jet and compare all inverse representatives. -/
example (v : Fixed (series f) l u) (hf : AnalyticAt ℂ f 0)
    (w : Represents u h) {g : ℂ → ℂ} (i : InverseAt h g)
    (e : Order (n+1) (fun z => discrepancy f l g z - r*z^n)) :
    (LinearMap.range (delta l n)).mkQ r = obs (series f) l u :=
  v.comparison_class hf w i e

example (v : Fixed (series f) l u) (hf : AnalyticAt ℂ f 0)
    (w : Represents u h) (e : Solves f l h (n+1)) :
    (fun g : ℂ → ℂ => (series g).coeff n - (series h).coeff n) ''
      {g | Represents u g ∧ Solves f l g (n+1)} = ↑(LinearMap.ker (delta l n)) :=
  v.differences_of_lifts hf w e

example (v : Fixed (series f) l u) (d : Nonresonant l) :
    ∃! q : Series, FormalExtension (series f) l u q :=
  v.unique_formal d

/-- Nonresonant case, f(w) = 2w + w². -/
example (b : ℂ) :
    Solves (fun z => 2*z + z^2) 2 (shear 2 b) 3 ↔ b = 1/2 := by
  let F : ℂ → ℂ := fun z => 2*z + z^2
  have hf : AnalyticAt ℂ F 0 := (analyticAt_const.mul analyticAt_id).add (analyticAt_id.pow 2)
  have h0 : F 0 = 0 := by simp [F]
  have hd : deriv F 0 = 2 := by
    have d := hasDerivAt_id' (0 : ℂ)
    change deriv ((fun z : ℂ => 2*z) + (fun z : ℂ => z)^2) 0 = 2
    simpa using ((d.const_mul 2).add (d.pow 2)).deriv
  have e : Order 3 (fun z => F z - 2*z - 1*z^2) := by
    simp only [F, add_sub_cancel_left, one_mul, sub_self]
    exact isBigO_zero _ _
  rw [second_coefficient (by norm_num) hf h0 hd (by norm_num),
    second_remainder (by norm_num) hf h0 hd e]
  norm_num

/-- Resonance with a nonzero obstruction. No analytic lift works. -/
example : ¬ ∃ g, LiftOf 2 id g ∧ Solves (shear 2 1) 1 g 3 := by
  have t := shear_leading 2 1
  have h : Order 3 (fun z => shear 2 1 (id z) - id (1*z) - 1*z^2) := by
    simpa only [one_mul, Leading, id_eq] using t
  have v := proposition_8_11_germ (by decide : 2 ≤ 2) one_ne_zero (shear_analytic 2 1)
    (shear_zero (by decide) 1) (shear_tangent (by decide) 1) analyticAt_id rfl (by simp) h
  rw [← v.2.1, obstruction_zero_iff (by decide) one_ne_zero]
  simp

/-- Resonance with vanishing obstruction. Every b works. -/
example (b : ℂ) : Solves id 1 (shear 2 b) 3 := by
  have hf : AnalyticAt ℂ (id : ℂ → ℂ) 0 := analyticAt_id
  have hd : deriv (id : ℂ → ℂ) 0 = 1 := by simp
  have e : Order 3 (fun z => id z - 1*z - 0*z^2) := by
    simp only [id_eq, one_mul, sub_self, zero_mul]
    exact isBigO_zero _ _
  rw [second_equation one_ne_zero hf rfl hd, second_remainder one_ne_zero hf rfl hd e]
  simp

end JetExamples

#print axioms ANNS.ChapterIV.Conjugacy.transport
#print axioms ANNS.ChapterIV.Conjugacy.delta
#print axioms ANNS.ChapterIV.Conjugacy.transport_apply
#print axioms ANNS.ChapterIV.Conjugacy.delta_apply
#print axioms ANNS.ChapterIV.Conjugacy.H1
#print axioms ANNS.ChapterIV.Conjugacy.obstruction
#print axioms ANNS.ChapterIV.Conjugacy.factor
#print axioms ANNS.ChapterIV.Conjugacy.normalized_change
#print axioms ANNS.ChapterIV.Conjugacy.obstruction_change
#print axioms ANNS.ChapterIV.Conjugacy.correction_eq
#print axioms ANNS.ChapterIV.Conjugacy.obstruction_zero_iff
#print axioms ANNS.ChapterIV.Conjugacy.correction_iff_sub_mem
#print axioms ANNS.ChapterIV.Conjugacy.correction_iff_nonresonant
#print axioms ANNS.ChapterIV.Conjugacy.correction_iff_resonant
#print axioms ANNS.ChapterIV.Conjugacy.Jet
#print axioms ANNS.ChapterIV.Conjugacy.jet
#print axioms ANNS.ChapterIV.Conjugacy.lift
#print axioms ANNS.ChapterIV.Conjugacy.lift_lt
#print axioms ANNS.ChapterIV.Conjugacy.lift_at
#print axioms ANNS.ChapterIV.Conjugacy.lift_gt
#print axioms ANNS.ChapterIV.Conjugacy.jet_lift
#print axioms ANNS.ChapterIV.Conjugacy.of_jet_eq
#print axioms ANNS.ChapterIV.Conjugacy.jet_succ_eq_lift
#print axioms ANNS.ChapterIV.Conjugacy.jet_succ_eq_iff
#print axioms ANNS.ChapterIV.Conjugacy.Conjugates
#print axioms ANNS.ChapterIV.Conjugacy.defect
#print axioms ANNS.ChapterIV.Conjugacy.conjugates_iff
#print axioms ANNS.ChapterIV.Conjugacy.defect_eq
#print axioms ANNS.ChapterIV.Conjugacy.defect_below
#print axioms ANNS.ChapterIV.Conjugacy.Conjugates.of_jet
#print axioms ANNS.ChapterIV.Conjugacy.Conjugates.succ_iff
#print axioms ANNS.ChapterIV.Conjugacy.Fixed
#print axioms ANNS.ChapterIV.Conjugacy.remainder
#print axioms ANNS.ChapterIV.Conjugacy.obs
#print axioms ANNS.ChapterIV.Conjugacy.ExtendsBy
#print axioms ANNS.ChapterIV.Conjugacy.fixed_of_representative
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.lower
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.normalized
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.change
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.canonical
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.normalized_change_of_lift
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.class_of_lift
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.independent
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.lift_iff
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.equation
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.zero_iff
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.zero_iff_lift
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.difference_iff
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.differences
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.nonresonant
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.resonant
#print axioms ANNS.ChapterIV.Conjugacy.lift_truncated
#print axioms ANNS.ChapterIV.Conjugacy.lift_converges
#print axioms ANNS.ChapterIV.Conjugacy.eval_coeff
#print axioms ANNS.ChapterIV.Conjugacy.polynomial
#print axioms ANNS.ChapterIV.Conjugacy.corrected
#print axioms ANNS.ChapterIV.Conjugacy.sum_eq_corrected
#print axioms ANNS.ChapterIV.Conjugacy.corrected_expansion
#print axioms ANNS.ChapterIV.Conjugacy.polynomial_expansion
#print axioms ANNS.ChapterIV.Conjugacy.corrected_diff
#print axioms ANNS.ChapterIV.Conjugacy.sum_below
#print axioms ANNS.ChapterIV.Conjugacy.sum_through
#print axioms ANNS.ChapterIV.Conjugacy.Order
#print axioms ANNS.ChapterIV.Conjugacy.taylor
#print axioms ANNS.ChapterIV.Conjugacy.Order.sub
#print axioms ANNS.ChapterIV.Conjugacy.Order.lower
#print axioms ANNS.ChapterIV.Conjugacy.monomial_zero
#print axioms ANNS.ChapterIV.Conjugacy.leading_unique
#print axioms ANNS.ChapterIV.Conjugacy.partial_zero
#print axioms ANNS.ChapterIV.Conjugacy.leading
#print axioms ANNS.ChapterIV.Conjugacy.order_iff
#print axioms ANNS.ChapterIV.Conjugacy.jet_eq_iff
#print axioms ANNS.ChapterIV.Conjugacy.series
#print axioms ANNS.ChapterIV.Conjugacy.has_series
#print axioms ANNS.ChapterIV.Conjugacy.series_eq
#print axioms ANNS.ChapterIV.Conjugacy.series_congr
#print axioms ANNS.ChapterIV.Conjugacy.Solves
#print axioms ANNS.ChapterIV.Conjugacy.solves_iff
#print axioms ANNS.ChapterIV.Conjugacy.fixed_of_analytic
#print axioms ANNS.ChapterIV.Conjugacy.lift_representative
#print axioms ANNS.ChapterIV.Conjugacy.coefficient
#print axioms ANNS.ChapterIV.Conjugacy.coefficient_eq
#print axioms ANNS.ChapterIV.Conjugacy.equation_318
#print axioms ANNS.ChapterIV.Conjugacy.coefficient_iff
#print axioms ANNS.ChapterIV.Conjugacy.Represents
#print axioms ANNS.ChapterIV.Conjugacy.Represents.jet_eq
#print axioms ANNS.ChapterIV.Conjugacy.represents_iff
#print axioms ANNS.ChapterIV.Conjugacy.represents_corrected
#print axioms ANNS.ChapterIV.Conjugacy.represents_polynomial
#print axioms ANNS.ChapterIV.Conjugacy.Represents.unique_next
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.tangent
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.solves_below
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.coefficient_change
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.represents_318
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.change_318
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.extension_iff
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.equation_319
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.vanishes
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.differences_analytic
#print axioms ANNS.ChapterIV.Conjugacy.Obs
#print axioms ANNS.ChapterIV.Conjugacy.fixed_polynomial
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.obs_lift
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.obs_iff
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.prescribed
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.differences_of_lifts
#print axioms ANNS.ChapterIV.Conjugacy.proposition_8_11
#print axioms ANNS.ChapterIV.Conjugacy.Order.same
#print axioms ANNS.ChapterIV.Conjugacy.Order.add
#print axioms ANNS.ChapterIV.Conjugacy.Order.mul
#print axioms ANNS.ChapterIV.Conjugacy.Order.scale
#print axioms ANNS.ChapterIV.Conjugacy.Order.power
#print axioms ANNS.ChapterIV.Conjugacy.power_order
#print axioms ANNS.ChapterIV.Conjugacy.first_order
#print axioms ANNS.ChapterIV.Conjugacy.linear_part
#print axioms ANNS.ChapterIV.Conjugacy.power_linear_part
#print axioms ANNS.ChapterIV.Conjugacy.Leading
#print axioms ANNS.ChapterIV.Conjugacy.Leading.congr
#print axioms ANNS.ChapterIV.Conjugacy.Leading.below
#print axioms ANNS.ChapterIV.Conjugacy.Leading.pre
#print axioms ANNS.ChapterIV.Conjugacy.Leading.pre_one
#print axioms ANNS.ChapterIV.Conjugacy.leading_iff
#print axioms ANNS.ChapterIV.Conjugacy.post_jet
#print axioms ANNS.ChapterIV.Conjugacy.Leading.post
#print axioms ANNS.ChapterIV.Conjugacy.Leading.post_one
#print axioms ANNS.ChapterIV.Conjugacy.Leading.reverse
#print axioms ANNS.ChapterIV.Conjugacy.InverseAt
#print axioms ANNS.ChapterIV.Conjugacy.inverse_at
#print axioms ANNS.ChapterIV.Conjugacy.Leading.inverse
#print axioms ANNS.ChapterIV.Conjugacy.discrepancy
#print axioms ANNS.ChapterIV.Conjugacy.transport_jet
#print axioms ANNS.ChapterIV.Conjugacy.discrepancy_294
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.comparison
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.comparison_class
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.inverse_sign
#print axioms ANNS.ChapterIV.Conjugacy.shear
#print axioms ANNS.ChapterIV.Conjugacy.shear_analytic
#print axioms ANNS.ChapterIV.Conjugacy.shear_zero
#print axioms ANNS.ChapterIV.Conjugacy.shear_tangent
#print axioms ANNS.ChapterIV.Conjugacy.shear_invertible
#print axioms ANNS.ChapterIV.Conjugacy.shear_leading
#print axioms ANNS.ChapterIV.Conjugacy.shear_jet
#print axioms ANNS.ChapterIV.Conjugacy.unique_shear
#print axioms ANNS.ChapterIV.Conjugacy.shear_add
#print axioms ANNS.ChapterIV.Conjugacy.shear_act
#print axioms ANNS.ChapterIV.Conjugacy.shear_action_on_fixed
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.unique_coefficient
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.exists_unique
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.free_coefficient
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.resonant_obstruction
#print axioms ANNS.ChapterIV.Conjugacy.initial
#print axioms ANNS.ChapterIV.Conjugacy.polynomial_initial
#print axioms ANNS.ChapterIV.Conjugacy.corrected_initial
#print axioms ANNS.ChapterIV.Conjugacy.initial_fixed
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.second
#print axioms ANNS.ChapterIV.Conjugacy.second_equation
#print axioms ANNS.ChapterIV.Conjugacy.second_coefficient
#print axioms ANNS.ChapterIV.Conjugacy.second_remainder
#print axioms ANNS.ChapterIV.Conjugacy.FormalExtension
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.agrees_with_recursion
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.compatible
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.unique_formal
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.formal_with_inverse
#print axioms ANNS.ChapterIV.Conjugacy.Fixed.all_degrees
#print axioms ANNS.ChapterIV.Conjugacy.LiftOf
#print axioms ANNS.ChapterIV.Conjugacy.liftOf_iff
#print axioms ANNS.ChapterIV.Conjugacy.lift_self
#print axioms ANNS.ChapterIV.Conjugacy.change_of_representative
#print axioms ANNS.ChapterIV.Conjugacy.proposition_8_11_germ
