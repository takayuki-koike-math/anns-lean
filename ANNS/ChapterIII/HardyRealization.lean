module

public import ANNS.ChapterIII.HardyCompletion
public import Oka.Bounded
public import Mathlib.Topology.Sequences

/-! # ANNS III.1.27. Holomorphic representatives under a local evaluation estimate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open UniformSpace

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {U : Set E}

omit [NormedSpace ℂ A] in
theorem dense_sequence (f : Completion A) :
    ∃ a : ℕ → A, Tendsto (fun n ↦ (a n : Completion A)) atTop (𝓝 f) := by
  obtain ⟨g,hg,h⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe f)
  choose a ha using hg
  exact ⟨a,by simpa only [ha] using h⟩

/-- Extend a continuous evaluation functional to the completion. -/
def extendFunctional (L : A →L[ℂ] ℂ) : Completion A →L[ℂ] ℂ :=
  L.extend Completion.toComplL

theorem extendFunctional_coe (L : A →L[ℂ] ℂ) (a : A) :
    extendFunctional L (a : Completion A) = L a :=
  L.extend_eq (e := Completion.toComplL) Completion.denseRange_coe
    (Completion.isUniformInducing_coe A) a

theorem extendFunctional_bound (L : A →L[ℂ] ℂ) {C : ℝ} (h : ∀ a : A, ‖L a‖ ≤ C * ‖a‖)
    (f : Completion A) : ‖extendFunctional L f‖ ≤ C * ‖f‖ := by
  refine Completion.induction_on f (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a
  rw [extendFunctional_coe,Completion.norm_coe]
  exact h a

/-- Pointwise evaluations are packaged separately from the uniform estimate. -/
def realize (e : E → A →L[ℂ] ℂ) (f : Completion A) (x : E) : ℂ :=
  extendFunctional (e x) f

theorem realize_coe (e : E → A →L[ℂ] ℂ) (a : A) (x : E) :
    realize e (a : Completion A) x = e x a := extendFunctional_coe _ _

variable {e : E → A →L[ℂ] ℂ} {f : Completion A} {a : ℕ → A}

theorem uniform_limit {C : ℝ} (h : ∀ x ∈ U, ∀ a, ‖e x a‖ ≤ C * ‖a‖)
    (ha : Tendsto (fun n ↦ (a n : Completion A)) atTop (𝓝 f)) :
    TendstoUniformlyOn (fun n x ↦ e x (a n)) (realize e f) atTop U := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun n ↦ C * ‖f - (a n : Completion A)‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := f)).sub ha).norm
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_eq_norm,realize,← extendFunctional_coe (e x),← map_sub]
  exact lt_of_le_of_lt (extendFunctional_bound _ (h x hx) _) hn

def LocallyBoundedEvaluation [TopologicalSpace E] (U : Set E) (e : E → A →L[ℂ] ℂ) : Prop :=
  ∀ x ∈ U, ∃ W ∈ 𝓝[U] x, ∃ C : ℝ, ∀ y ∈ W, ∀ a, ‖e y a‖ ≤ C * ‖a‖

theorem locally_uniform_limit [TopologicalSpace E] (h : LocallyBoundedEvaluation U e)
    (ha : Tendsto (fun n ↦ (a n : Completion A)) atTop (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun n x ↦ e x (a n)) (realize e f) atTop U := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  obtain ⟨W,hw,C,hC⟩ := h x hx
  exact ⟨W,hw,Metric.tendstoUniformlyOn_iff.mp (uniform_limit hC ha) ε hε⟩

theorem realize_analytic [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hU : IsOpen U)
    (he : ∀ a, DifferentiableOn ℂ (fun x ↦ e x a) U)
    (h : LocallyBoundedEvaluation U e) (f : Completion A) :
    AnalyticOnNhd ℂ (realize e f) U := by
  obtain ⟨a,ha⟩ := dense_sequence f
  let _ := FiniteDimensional.proper ℂ E
  exact Oka.Cauchy.analyticOnNhd_of_differentiableOn hU
    (Oka.Preparation.holomorphic_locally_uniform_limit_fderiv hU
      (fun n ↦ he (a n)) (locally_uniform_limit h ha)).1

end ANNS.ChapterIII.Hardy
