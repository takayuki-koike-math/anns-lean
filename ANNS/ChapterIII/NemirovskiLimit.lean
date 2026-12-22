module

public import ANNS.ChapterIII.NemirovskiMajorant

/-! # ANNS III.2.191. Dominated convergence on the collar, for every measure finite on compact sets. -/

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

include c k hc hd in
theorem strip_integrable (a₀ : ℝ) :
    Integrable ((strip ψ a).indicator (expression (lower a₀) ψ P Q)) μ := by
  apply (integrable_indicator_iff (show IsOpen (strip ψ a) from isOpen_Ioo.preimage c).measurableSet).mpr
  exact (ContinuousOn.integrableOn_compact k
    (expression_continuous c hc hd (lower_smooth a₀)).continuousOn).mono_set strip_slab

include c k hc hd d in
theorem cutoff_limit :
    Tendsto (fun n => ∫ x, expression (weight a n) ψ P Q x ∂μ) atTop
      (𝓝 (∫ x, (strip ψ a).indicator (expression (lower a) ψ P Q) x ∂μ)) := by
  obtain ⟨R,hR,b⟩ := d.bound c hd k
  obtain ⟨C,_,u⟩ := upper_bound
  let H := (slab ψ a).indicator (majorant a R C ψ P Q)
  have i : Integrable H μ :=
    (integrable_indicator_iff k.isClosed.measurableSet).mpr
      (ContinuousOn.integrableOn_compact k (majorant_continuous c hc hd a R C).continuousOn)
  refine tendsto_integral_of_dominated_convergence H
    (fun n => (expression_continuous c hc hd (weight_smooth a n)).aestronglyMeasurable)
    i (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · by_cases h : x ∈ slab ψ a
    · exact (expression_bound hR (u n (ψ x)) (b x h)).trans_eq (indicator_of_mem h _).symm
    have v : x ∉ strip ψ a := fun hx => h (strip_slab hx)
    rw [expression_off v,norm_zero,show H x = 0 from indicator_of_notMem h _]
  · exact tendsto_const_nhds.congr' ((expression_stable a ψ P Q x).mono fun _ h => h.symm)

end ANNS.ChapterIII.Nemirovski

