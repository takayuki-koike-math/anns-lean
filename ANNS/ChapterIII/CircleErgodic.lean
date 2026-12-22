module

public import ANNS.ChapterIII.CircleCover
public import ANNS.ChapterIII.CircleDensity
public import Mathlib.MeasureTheory.Group.Circle

/-! # Non-singular ergodicity (ANNS III.3.4)

The proof chooses a density point in the original length coordinate and
transports the estimate by the smooth map, without assuming absolute
continuity of the Denjoy conjugacy.
-/

@[expose] public section

open Filter Function Set MeasureTheory Topology

namespace ANNS.ChapterIII.Dynamics

noncomputable section

namespace Denjoy

open Convergents

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {P : ℝ → T} {g : T → T}

/-- Non-singular ergodicity in any model of the unit circle with the
projection of length in turns. -/
theorem quasi_ergodic [IsFiniteMeasure μ] (F : CircleDeg1Liftˣ)
    (hf : ContDiff ℝ 2 (F : CircleDeg1Lift))
    (hi : ContDiff ℝ 1 (↑F⁻¹ : CircleDeg1Lift))
    (hα : Irrational (F : CircleDeg1Lift).translationNumber)
    (hm : Measurable P) (hp : ∀ t : ℝ, MeasurePreserving P (volume.restrict (Ioc t (t+1))) μ)
    (hper : Periodic P 1) (hg : Measurable g) (hc : Semiconj P (F : CircleDeg1Lift) g) :
    QuasiErgodic g μ := by
  apply QuasiErgodic.of_preimage_eq_of_measurable hg (nonsingular F hi hp hg hc)
  intro s hms hgs
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hzero : μ s = 0
  · exact Or.inl (ae_eq_empty.mpr hzero)
  refine Or.inr (ae_eq_univ.mpr ?_)
  let f : CircleDeg1Lift := F
  let α := f.translationNumber
  let k := ⌊α⌋
  let θ := Int.fract α
  have hθ : Irrational θ := hα.sub_intCast k
  have h : θ ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) hθ.ne_zero.symm,Int.fract_lt_one _⟩
  have hαθ : α = θ + k := (Int.fract_add_floor α).symm
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hi' := hi.differentiable one_ne_zero
  have hpos := positive_derivative F hd hi'
  obtain ⟨L,hL,hl⟩ := log_control F hf hi'
  obtain ⟨H,_,_,hu,hs⟩ := real_semiconjugacy (f := F) hα
  have hs' : ∀ z, H (f z) = H z + (θ + k) := by rw [← hαθ]; exact hs
  have hstrict := no_collapsed_interval F hf hi' hθ h k hs'
  let V := (CircleDeg1Lift.isUnit_iff_bijective.mpr (show Bijective H from
    ⟨hstrict.injective,hu⟩)).unit
  have hR : volume (P ⁻¹' s) ≠ 0 := by
    intro he
    exact hzero ((lift_measure hp 0 hms).symm.trans (measure_mono_null inter_subset_left he))
  obtain ⟨x,A,B,hw,ht⟩ := shrinking_windows (hm hms) hR V (den_pos hθ h) (den_tendsto hθ h)
  have hbound (n : ℕ) : μ.real sᶜ ≤ 8 * (Real.exp (8*L) *
      (volume.real (Icc (A n) (B n) \ P ⁻¹' s) / (B n - A n))) := by
    obtain ⟨hcop,he,hb⟩ := shifted_approximant hθ h k n
    have he' : |(den θ n:ℝ)*(θ+k) - ((num θ n + den θ n*k : ℤ):ℝ)| <
        1 / (den θ n:ℝ) := by rw [he]; exact hb
    exact transfer_window hms hgs hp hper hc hd hpos hL hl hs' hcop he' (hw n)
  have ht' := (ht.const_mul (Real.exp (8*L))).const_mul 8
  rw [mul_zero,mul_zero] at ht'
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    (le_antisymm (ge_of_tendsto ht' (Eventually.of_forall hbound)) measureReal_nonneg)

end Denjoy

/-- The normalized length on U(1), obtained by pushing the Haar measure
of R/Z forward by the exponential map. -/
def normalizedLength : Measure Circle :=
  Measure.map unitCircleEquiv (volume : Measure (AddCircle (1:ℝ)))

theorem normalizedLength_preserving :
    MeasurePreserving unitCircleEquiv volume normalizedLength :=
  ⟨unitCircleEquiv.continuous.measurable,rfl⟩

theorem normalizedLength_probability : IsProbabilityMeasure normalizedLength := by
  constructor
  rw [← normalizedLength_preserving.measure_preimage MeasurableSet.univ.nullMeasurableSet,
    preimage_univ]
  exact UnitAddCircle.measure_univ

theorem normalizedLength_projection (t : ℝ) :
    MeasurePreserving (fun z : ℝ => Circle.exp (2 * Real.pi * z))
      (volume.restrict (Ioc t (t+1))) normalizedLength := by
  have h := normalizedLength_preserving.comp (UnitAddCircle.measurePreserving_mk t)
  exact (show unitCircleEquiv ∘ ((↑) : ℝ → AddCircle (1:ℝ)) =
    fun z : ℝ => Circle.exp (2 * Real.pi * z) from funext unitCircleEquiv_coe) ▸ h

/-- ANNS Theorem III.3.4. Both directions preserve null sets. Invariance
modulo null sets implies measure zero or full measure. -/
theorem theorem_3_4 {g : Circle ≃ₜ Circle} (hg : PreservesUnitOrientation g)
    (hf : ContDiff ℝ 2 (unitOrientationLift hg : CircleDeg1Lift))
    (hi : ContDiff ℝ 1 (↑(unitOrientationLift hg)⁻¹ : CircleDeg1Lift))
    {θ : ℝ} (hθ : Irrational θ) (hr : unitRotationNumber hg = (θ : AddCircle (1:ℝ))) :
    QuasiErgodic g normalizedLength ∧ QuasiMeasurePreserving g.symm normalizedLength normalizedLength := by
  have := normalizedLength_probability
  let F := unitOrientationLift hg
  let P := fun z : ℝ => Circle.exp (2 * Real.pi * z)
  have hP : Measurable P := (normalizedLength_projection 0).measurable
  have hp : Periodic P 1 := by
    intro z
    unfold P
    rw [mul_add,mul_one,Circle.exp_add_two_pi]
  have hα : Irrational (F : CircleDeg1Lift).translationNumber :=
    irrational_of_rotationClass hθ (show rotationClass F = _ from hr)
  have hc : Semiconj P (F : CircleDeg1Lift) g := unitOrientationLift_projection hg
  have hc' : Semiconj P (↑F⁻¹ : CircleDeg1Lift) g.symm := by
    intro x
    apply g.injective
    rw [g.apply_symm_apply,← hc]
    change P ((↑F * ↑F⁻¹ : CircleDeg1Lift) x) = _
    simp
  refine ⟨Denjoy.quasi_ergodic F hf hi hα hP normalizedLength_projection hp g.continuous.measurable hc,
    Denjoy.nonsingular F⁻¹ ?_ normalizedLength_projection g.symm.continuous.measurable hc'⟩
  rw [inv_inv]
  exact hf.of_le (by norm_num)

end
end ANNS.ChapterIII.Dynamics
