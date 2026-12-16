module

public import ANNS.ChapterI.LineExponential
public import ANNS.ChapterI.CircleWinding

/-! # ANNS Exercise II.2(ii). The positive generator and the obstruction to a logarithm -/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval

namespace ANNS.ChapterII

namespace AnnularExponential

def domain : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}

theorem open_domain : IsOpen domain :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem nonzero (x : domain) : x.val ≠ 0 := by
  have h := x.property.1
  intro he
  rw [he, norm_zero] at h
  norm_num at h

def generator : Path (1 : Circle) 1 where
  toFun t := circleCover t
  continuous_toFun := circleCover_covering.continuous.comp continuous_subtypeVal
  source' := circleCover_zero
  target' := by simp [circleCover, Circle.exp_two_pi]

theorem generator_winding : winding (loopClass generator) = 1 :=
  winding_eq_of_lift generator ⟨fun t ↦ t.val,continuous_subtypeVal⟩ 1 rfl rfl
    (by simp)

def traverse (t : I) : domain :=
  ⟨(generator t : ℂ), by
    change 1 / 2 < ‖(generator t : ℂ)‖ ∧ ‖(generator t : ℂ)‖ < 2
    rw [Circle.norm_coe]
    norm_num⟩

theorem traverse_continuous : Continuous traverse :=
  (continuous_subtypeVal.comp generator.continuous).subtype_mk _

theorem traverse_closed : traverse 1 = traverse 0 :=
  Subtype.ext (congrArg (fun x : Circle ↦ (x : ℂ)) (generator.target.trans generator.source.symm))

theorem traverse_exp (t : I) : (traverse t).val = Complex.exp ((t.val : ℂ) * period) := by
  change (Circle.exp (2 * Real.pi * t.val) : ℂ) = _
  rw [Circle.coe_exp]
  unfold period
  push_cast
  ring_nf

/-- The obstruction is already topological. The two lifts of the circle agree at zero
and hence everywhere, which is incompatible with their different endpoint increments. -/
theorem no_continuous_log (F : domain → ℂ) (hF : Continuous F)
    (he : ∀ z, Complex.exp (F z) = z.val) : False := by
  let G := F ∘ traverse
  let H := fun t : I ↦ G 0 + (t.val : ℂ) * period
  have h0 : Complex.exp (G 0) = 1 := by
    rw [show G 0 = F (traverse 0) from rfl, he, traverse_exp]
    simp
  have hl : G = H := by
    apply cov.eq_of_comp_eq (hF.comp traverse_continuous) (by unfold H; fun_prop) _ 0
    · simp [H, G]
    · funext t
      apply Subtype.ext
      change Complex.exp (F (traverse t)) = Complex.exp (G 0 + _)
      rw [he, traverse_exp, Complex.exp_add, h0, one_mul]
  have hh : H 1 = G 0 := (congrFun hl 1).symm.trans (congrArg F traverse_closed)
  apply period_ne
  simpa [H] using hh

theorem exercise_II_2_ii :
    ¬ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F domain ∧ ∀ z ∈ domain, Complex.exp (F z) = z := by
  rintro ⟨F,hF,he⟩
  exact no_continuous_log (fun x ↦ F x.val)
    (continuousOn_iff_continuous_domRestrict.mp hF.continuousOn) (fun x ↦ he _ x.property)

end AnnularExponential

end ANNS.ChapterII
