module

public import ANNS.ChapterI.CurveSuperposition
public import ANNS.ChapterI.SmoothFixedPoints
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The Picard operator on a Banach space of continuous curves

Time is rescaled to [0,1]. The parameter-dependent operator is
`(t,x,g) ↦ (s ↦ x + t • ∫₀ˢ v(g(u)) du)`.
Its vertical derivative vanishes at t=0. All statements here concern the
actual integral operator on the full Banach space of continuous curves.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory intervalIntegral
open scoped Topology ContDiff

namespace ANNS.CurveCalculus

abbrev UnitInterval := Icc (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Extend a continuous curve constantly beyond each endpoint. -/
def extend (g : C(UnitInterval, E)) : C(ℝ, E) :=
  g.comp ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
@[simp] theorem extend_apply (g : C(UnitInterval, E)) (s : UnitInterval) :
    extend g s = g s := by
  change g (projIcc 0 1 zero_le_one s) = g s
  rw [projIcc_of_mem _ s.property]

/-- Integration from zero, as a continuous curve. -/
def primitive (g : C(UnitInterval, E)) : C(UnitInterval, E) :=
  ⟨fun s ↦ ∫ u in (0 : ℝ)..(s : ℝ), extend g u,
    (intervalIntegral.differentiable_integral_of_continuous (extend g).continuous).continuous.comp
      continuous_subtypeVal⟩

theorem norm_primitive_le (g : C(UnitInterval, E)) : ‖primitive g‖ ≤ ‖g‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg g)).mpr
  intro s
  calc
    _ ≤ ‖g‖ * |(s : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u _ ↦ g.norm_coe_le_norm _)
    _ ≤ ‖g‖ := by
      rw [sub_zero, abs_of_nonneg s.property.1]
      exact mul_le_of_le_one_right (norm_nonneg _) s.property.2

/-- The Volterra integration operator has operator norm at most one. -/
def primitiveCLM : C(UnitInterval, E) →L[ℝ] C(UnitInterval, E) :=
  LinearMap.mkContinuous
    { toFun := primitive
      map_add' := fun g h ↦ by
        ext s
        exact intervalIntegral.integral_add
          ((extend g).continuous.intervalIntegrable _ _) ((extend h).continuous.intervalIntegrable _ _)
      map_smul' := fun c g ↦ by
        ext s
        exact intervalIntegral.integral_smul c (extend g) }
    1 (by intro g; change ‖primitive g‖ ≤ 1 * ‖g‖; rw [one_mul]; exact norm_primitive_le g)

@[simp] theorem primitiveCLM_apply (g : C(UnitInterval, E)) : primitiveCLM g = primitive g := rfl

/-- The rescaled Picard operator with time and initial-value parameters. -/
def picard (v : C(E, E)) (z : (ℝ × E) × C(UnitInterval, E)) : C(UnitInterval, E) :=
  ContinuousMap.const _ z.1.2 + z.1.1 • primitiveCLM (v.comp z.2)

theorem picard_apply (v : C(E, E)) (t : ℝ) (x : E) (g : C(UnitInterval, E))
    (s : UnitInterval) :
    picard v ((t, x), g) s = x + t • ∫ u in (0 : ℝ)..(s : ℝ), extend (v.comp g) u := rfl

@[simp] theorem picard_zero (v : C(E, E)) (x : E) (g : C(UnitInterval, E)) :
    picard v ((0, x), g) = ContinuousMap.const _ x := by simp [picard]

/-- The actual Picard operator is jointly Ck in time, initial value and curve. -/
theorem contDiff_picard {n : ℕ∞} (v : C(E, E)) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (picard v) := by
  have hx : ContDiff ℝ n (fun z : (ℝ × E) × C(UnitInterval, E) ↦ z.1.2) :=
    contDiff_snd.comp contDiff_fst
  have ht : ContDiff ℝ n (fun z : (ℝ × E) × C(UnitInterval, E) ↦ z.1.1) :=
    contDiff_fst.comp contDiff_fst
  exact ((ContinuousLinearMap.const ℝ UnitInterval).contDiff.comp hx).add
    (ht.smul (primitiveCLM.contDiff.comp ((contDiff_postcomp v hv).comp contDiff_snd)))

/-- At zero time the derivative in the curve direction is zero. -/
theorem picard_vertical_derivative_zero {n : ℕ∞} (hn : n ≠ 0)
    (v : C(E, E)) (hv : ContDiff ℝ n v) (x : E) (g : C(UnitInterval, E)) :
    fderiv ℝ (picard v) ((0, x), g) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × E) C(UnitInterval, E) = 0 := by
  have hd := ((contDiff_picard v hv).differentiable (by exact_mod_cast hn) _).hasFDerivAt.comp g
    ((hasFDerivAt_const (0, x) g).prodMk (hasFDerivAt_id g))
  have he : (fun h : C(UnitInterval, E) ↦ picard v ((0, x), h)) =
      fun _ ↦ ContinuousMap.const UnitInterval x := by ext h s; simp
  change HasFDerivAt (fun h : C(UnitInterval, E) ↦ picard v ((0, x), h))
    (fderiv ℝ (picard v) ((0, x), g) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × E) C(UnitInterval, E)) g at hd
  rw [he] at hd
  exact hd.unique (hasFDerivAt_const _ _)

/-- Applying the implicit-function theorem to the genuine Picard equation.
The family g is only assumed continuous and to solve the integral equation
locally; its Ck regularity is a conclusion. -/
theorem contDiffAt_picard_fixedPoints {n : ℕ∞} (hn : n ≠ 0)
    (v : C(E, E)) (hv : ContDiff ℝ n v)
    {g : ℝ × E → C(UnitInterval, E)} {x : E}
    (hg : ContinuousAt g (0, x))
    (he : ∀ᶠ p in 𝓝 (0, x), picard v (p, g p) = g p) :
    ContDiffAt ℝ n g (0, x) := by
  apply ANNS.FixedPoint.contDiffAt_of_norm_lt_one (by exact_mod_cast hn)
    (contDiff_picard v hv).contDiffAt hg he
  rw [picard_vertical_derivative_zero hn v hv, norm_zero]
  exact zero_lt_one

end ANNS.CurveCalculus
