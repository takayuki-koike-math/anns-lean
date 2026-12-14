module

public import ANNS.Foundations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Nonlinear superposition on a Banach space of continuous curves

For a compact parameter space X, composition by a Ck map E → F is Ck as
a map C(X,E) → C(X,F) in the uniform norms. The derivative is pointwise
multiplication by the field of derivatives. This is the uniform, rather
than merely pointwise, differentiability needed by the Picard operator.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function
open scoped Topology ContDiff

namespace ANNS.CurveCalculus

universe u v

variable {X : Type v} {E F : Type u} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous field of linear maps acts continuously on continuous curves. -/
def multiplier (A : C(X, E →L[ℝ] F)) : C(X, E) →L[ℝ] C(X, F) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨fun x ↦ A x (h x), A.continuous.clm_apply h.continuous⟩
      map_add' := fun h k ↦ ContinuousMap.ext (fun x ↦ map_add (A x) (h x) (k x))
      map_smul' := fun c h ↦ ContinuousMap.ext (fun x ↦ map_smul (A x) c (h x)) }
    ‖A‖ (by
      intro h
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr
      intro x
      exact (A x).le_opNorm (h x) |>.trans
        (mul_le_mul (A.norm_coe_le_norm x) (h.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)))

@[simp] theorem multiplier_apply (A : C(X, E →L[ℝ] F)) (h : C(X, E)) (x : X) :
    multiplier A h x = A x (h x) := rfl

theorem norm_multiplier_le (A : C(X, E →L[ℝ] F)) : ‖multiplier A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro h
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr
  intro x
  exact (A x).le_opNorm (h x) |>.trans
    (mul_le_mul (A.norm_coe_le_norm x) (h.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

/-- Pointwise multiplication is linear and continuous also in the operator field. -/
def multiplierCLM : C(X, E →L[ℝ] F) →L[ℝ] C(X, E) →L[ℝ] C(X, F) :=
  LinearMap.mkContinuous
    { toFun := multiplier (X := X) (E := E) (F := F)
      map_add' := fun A B ↦ by ext h x; simp
      map_smul' := fun c A ↦ by ext h x; simp }
    1 (by intro A; change ‖multiplier A‖ ≤ 1 * ‖A‖; rw [one_mul]; exact norm_multiplier_le A)

@[simp] theorem multiplierCLM_apply (A : C(X, E →L[ℝ] F)) : multiplierCLM A = multiplier A := rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Uniform control near a compact curve image, including points outside that image. -/
theorem uniform_near_curve (f : C(E, F)) (g : C(X, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : X, ∀ y : E, ‖y - g x‖ < δ → ‖f y - f (g x)‖ < ε := by
  let σ (u : E) : C(X, F) :=
    ⟨fun x ↦ f (g x + u), f.continuous.comp (g.continuous.add continuous_const)⟩
  have hc : Continuous σ := ContinuousMap.continuous_of_continuous_uncurry _
    (f.continuous.comp ((g.continuous.comp continuous_snd).add continuous_fst))
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
  refine ⟨δ, hδ, fun x y hy ↦ ?_⟩
  have hh := (ContinuousMap.dist_apply_le_dist (f := σ (y - g x)) (g := σ 0) x).trans_lt
    (hb (show dist (y - g x) 0 < δ from by simpa only [dist_zero_right] using hy))
  simpa only [σ, ContinuousMap.coe_mk, add_sub_cancel, add_zero, dist_eq_norm] using hh

/-- The derivative of nonlinear superposition in the uniform norm. -/
theorem hasFDerivAt_postcomp (f : C(E, F)) (hf : ContDiff ℝ 1 f) (g : C(X, E)) :
    HasFDerivAt (fun h : C(X, E) ↦ f.comp h)
      (multiplier ((⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ : C(E, E →L[ℝ] F)).comp g)) g := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := uniform_near_curve
    (⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ : C(E, E →L[ℝ] F)) g hε
  filter_upwards [Metric.ball_mem_nhds g hδ] with h hh
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  have hx : h x ∈ Metric.ball (g x) δ :=
    (ContinuousMap.dist_apply_le_dist x).trans_lt hh
  have he := (convex_ball (g x) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ ↦ hf.differentiable_one y)
    (fun y hy ↦ (hb x y (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)).le)
    (Metric.mem_ball_self hδ) hx
  exact he.trans (mul_le_mul_of_nonneg_left ((h - g).norm_coe_le_norm x) hε.le)

/-- Ck nonlinear superposition, for every finite order. -/
theorem contDiff_postcomp_nat (n : ℕ) (f : C(E, F)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun g : C(X, E) ↦ f.comp g) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr f.continuous_postcomp
  | succ n ih =>
    let df : C(E, E →L[ℝ] F) := ⟨fderiv ℝ f, hf.continuous_fderiv (by simp)⟩
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun g ↦ multiplier (df.comp g), ?_, ?_⟩
    · exact (multiplierCLM (X := X) (E := E) (F := F)).contDiff.comp
        (ih df (hf.fderiv_right (m := (n : ℕ∞ω)) (by simp)))
    · intro g
      exact hasFDerivAt_postcomp f (hf.of_le (by simp)) g

/-- Smooth and finite-order superposition on continuous curves. -/
theorem contDiff_postcomp {n : ℕ∞} (f : C(E, F)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun g : C(X, E) ↦ f.comp g) := by
  rw [contDiff_iff_forall_nat_le] at hf ⊢
  exact fun k hk ↦ contDiff_postcomp_nat k f (hf k hk)

end ANNS.CurveCalculus
