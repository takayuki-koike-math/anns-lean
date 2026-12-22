module

public import ANNS.ChapterIII.GradientVectorGerms
public import ANNS.ChapterIII.GradientZeroBound
public import Oka.Nullstellensatz

/-! # ANNS III.2.57. Uniqueness under a differential inequality on an analytic set and a power comparison. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GradientGraph

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Set Function Filter Topology Metric
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ComplexTangent
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : E → ℂ} {p : E} {C : ℝ} {g : V → E} {b : V} {Z : Set E}
open Oka.Second
variable {T : E → ℂ} {W : Set E}

theorem analytic_zeros [FiniteDimensional ℂ V] {f : E → V}
    (hf : AnalyticAt ℂ f p) : AnalyticSetAt {y | f y = 0} p := by
  let e := basis V
  refine ⟨_,fun i x => e (f x) i,(analyticAt_pi_iff
    (f := fun i x => e (f x) i)).mp ((e.analyticAt _).comp hf),?_⟩
  apply Eventually.of_forall
  intro x
  change f x = 0 ↔ ∀ i, e (f x) i = 0
  rw [← e.map_eq_zero_iff (x := f x)]
  exact funext_iff

variable [FiniteDimensional ℂ E]

theorem zero_on_set (ha : AnalyticSetAt Z p) (hF : AnalyticAt ℂ F p) (hz : F p = 0)
    (hc : 0 < C) (hb : ∀ᶠ x in 𝓝 p, x ∈ Z → ‖fderiv ℂ F x‖ ≤ C * ‖F x‖) :
    ∀ᶠ x in 𝓝 p, x ∈ Z → F x = 0 := by
  by_contra h
  have hd : p ∈ closure (Z \ {x | F x = 0}) := by
    rw [mem_closure_iff_frequently]
    simpa only [Filter.Frequently,Set.mem_sdiff,Set.mem_ofPred_eq,not_and,not_not] using h
  obtain ⟨k,b,g,hg,he,hi,hn⟩ := test_map ha (analytic_zeros hF) hz hd
  let := FiniteDimensional.completeSpace ℂ E
  apply hn
  filter_upwards [zero_on_chart hF hz hc hb hg he hi] with y hy
  exact not_not.mpr hy

/-- Vanishing of T on the zero divisor of F inside Z yields a local
power bound with a single bounded holomorphic coefficient on Z. -/
theorem power_bound (ha : AnalyticSetAt Z p) (hF : AnalyticAt ℂ F p)
    (hT : AnalyticAt ℂ T p) (hz : ∀ᶠ x in 𝓝 p, x ∈ Z → F x = 0 → T x = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x in 𝓝 p, x ∈ Z → ‖T x‖ ^ m ≤ C * ‖F x‖ := by
  obtain ⟨k,f,hf,he⟩ := ha
  let u : Option (Fin k) → E → ℂ := fun i => i.elim F f
  have hu : ∀ i, AnalyticAt ℂ (u i) p := by
    rintro (_|i)
    · exact hF
    · exact hf i
  have hv : ∀ᶠ x in 𝓝 p, (∀ i, u i x = 0) → T x = 0 := by
    filter_upwards [hz,he] with x hx hx' h
    exact hx (hx'.mpr fun i => h (some i)) (h none)
  obtain ⟨m,hm,c,hc,h⟩ := (Oka.Nullstellensatz.analytic u hu hT).mp hv
  refine ⟨m,hm,‖c none p‖+1,by positivity,?_⟩
  filter_upwards [h,he,(hc none).continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one ‖c none p‖))] with x hx hx' hb hz'
  have hs : T x ^ m = c none x * F x := by
    rw [hx,Fintype.sum_option]
    simp [u,hx'.mp hz']
  rw [← norm_pow,hs,norm_mul]
  exact mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)

end ANNS.ChapterIII.GradientGraph

