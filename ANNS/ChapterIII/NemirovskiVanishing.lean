module

public import ANNS.ChapterIII.NemirovskiLimit

/-! # ANNS III.2.191. The sign argument concluding vanishing of the tangential density from the compactly supported Stokes identities. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2170000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Filter Function
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {ψ g : X → ℝ} {x y : X} {a b t : ℝ}
variable {V W U K M : Set X}
open Real (smoothTransition)
open MeasureTheory
variable {s r C : ℝ} {n : ℕ}
variable {P Q : X → ℝ}
variable (c : Continuous ψ) (k : IsCompact (slab ψ a)) (hc : Continuous P) (hd : Continuous Q)
variable [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
variable (d : DividesNear ψ Q)

variable [μ.IsOpenPosMeasure]

omit [T2Space X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem zero_of_indicator {f : X → ℝ} (o : IsOpen U) (h : Continuous f)
    (i : Integrable (U.indicator f) μ) (p : ∀ x ∈ U, 0 ≤ f x)
    (z : (∫ x, U.indicator f x ∂μ) = 0) (x : X) (hx : x ∈ U) : f x = 0 := by
  have nn : 0 ≤ U.indicator f := by
    intro y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
      exact p y hy
    rw [indicator_of_notMem hy]
    exact le_rfl
  have a := (integral_eq_zero_iff_of_nonneg nn i).mp z
  by_contra h'
  have w : IsOpen (U ∩ f ⁻¹' {0}ᶜ) := o.inter (isClosed_singleton.isOpen_compl.preimage h)
  refine (w.measure_pos μ ⟨x,hx,h'⟩).ne' (measure_mono_null ?_ (ae_iff.mp a))
  intro y hy e
  exact hy.2 ((indicator_of_mem hy.1 f).symm.trans e)

include c k hc hd d in
theorem vanish (p : ∀ x ∈ strip ψ a, 0 ≤ P x) (q : ∀ x ∈ strip ψ a, 0 ≤ Q x)
    (z : ∀ n : ℕ, (∫ x, expression (weight a n) ψ P Q x ∂μ) = 0) :
    ∀ x ∈ strip ψ a, P x = 0 ∧ Q x = 0 := by
  have h := cutoff_limit c k hc hd μ d
  simp_rw [z] at h
  have e : (∫ x, (strip ψ a).indicator (expression (lower a) ψ P Q) x ∂μ) = 0 :=
    tendsto_nhds_unique h tendsto_const_nhds
  have nn (x) (hx : x ∈ strip ψ a) : 0 ≤ expression (lower a) ψ P Q x := by
    obtain ⟨v,w⟩ := lower_pos hx.1
    exact add_nonneg (mul_nonneg (sq_nonneg _) (p _ hx))
      (mul_nonneg v.le (mul_nonneg w.le (q _ hx)))
  intro x hx
  have y := zero_of_indicator μ (show IsOpen (strip ψ a) from isOpen_Ioo.preimage c)
    (expression_continuous c hc hd (lower_smooth a)) (strip_integrable c k hc hd μ a)
    nn e x hx
  rw [expression] at y
  obtain ⟨v,w⟩ := lower_pos hx.1
  obtain ⟨a₁,a₂⟩ := (add_eq_zero_iff_of_nonneg
    (mul_nonneg (sq_nonneg _) (p _ hx)) (mul_nonneg v.le (mul_nonneg w.le (q _ hx)))).mp y
  exact ⟨(mul_eq_zero.mp a₁).resolve_left (pow_ne_zero _ v.ne'),
    (mul_eq_zero.mp ((mul_eq_zero.mp a₂).resolve_left v.ne')).resolve_left w.ne'⟩

end ANNS.ChapterIII.Nemirovski

