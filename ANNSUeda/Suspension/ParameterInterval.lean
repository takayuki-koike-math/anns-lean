module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # ANNS IV.7. Differentiate a holomorphic parameter over a compact real interval. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open MeasureTheory Metric
open scoped Interval

theorem tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} {P : X → Y → Prop} (hk : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ p : X × Y in 𝓝 (x,y), P p.1 p.2) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, P z y := by
  let D := {p : X × Y | P p.1 p.2}
  have hs : ({x} : Set X) ×ˢ K ⊆ interior D := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain rfl : a = x := ha
    exact mem_interior_iff_mem_nhds.mpr (h b hb)
  obtain ⟨U,V,hu,_,hx,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hs
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with z hz y hy
  exact interior_subset (hsub (show (z,y) ∈ U ×ˢ V from ⟨hz,hv hy⟩))

def avg (F : ℂ × ℂ → ℂ) (w : ℂ) := ∫ t : ℝ in 0..1, F (w,t)

def dFirst (F : ℂ × ℂ → ℂ) (x : ℂ × ℂ) := fderiv ℂ F x (1,0)

theorem dFirst_has {F : ℂ × ℂ → ℂ} {z w : ℂ} (h : ContDiffAt ℂ 1 F (z,w)) :
    HasDerivAt (fun t => F (t,w)) (dFirst F (z,w)) z :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z w))

theorem dFirst_cont {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (h : ContDiffAt ℂ 1 F p) :
    ContinuousAt (dFirst F) p :=
  (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

theorem avg_has {F : ℂ × ℂ → ℂ} {x : ℂ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℂ 1 F (x,t)) :
    IntervalIntegrable (fun t : ℝ => dFirst F (x,t)) volume 0 1 ∧
    HasDerivAt (avg F) (avg (dFirst F) x) x := by
  have hn : ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℂ 1 F (z,t) := by
    apply tube isCompact_Icc
    intro t ht
    have hc : ContinuousAt (fun p : ℂ × ℝ => (p.1,(p.2:ℂ))) (x,t) := by fun_prop
    exact hc.eventually ((h t ht).eventually (by simp))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hn
  have H {z : ℂ} (hz : z ∈ closedBall x r) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℂ 1 F (z,t) := hs hz t ht
  have hc : ContinuousOn (fun p : ℂ × ℝ => dFirst F (p.1,p.2))
      (closedBall x r ×ˢ Icc (0:ℝ) 1) := by
    intro p hp
    have hl : ContinuousAt (fun p : ℂ × ℝ => (p.1,(p.2:ℂ))) p := by fun_prop
    exact ((dFirst_cont (H hp.1 p.2 hp.2)).comp (f := fun p : ℂ × ℝ => (p.1,(p.2:ℂ))) hl).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hsub : Ι (0:ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hF {z : ℂ} (hz : z ∈ closedBall x r) :
      ContinuousOn (fun t : ℝ => F (z,t)) (Icc 0 1) :=
    fun t ht => ((H hz t ht).continuousAt.comp (f := fun t : ℝ => (z,(t:ℂ)))
      (continuous_const.prodMk Complex.continuous_ofReal).continuousAt).continuousWithinAt
  apply intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => F (z,t)) (F' := fun z t => dFirst F (z,t))
    (bound := fun _ => C) (closedBall_mem_nhds x hr)
  · filter_upwards [closedBall_mem_nhds x hr] with z hz
    exact ((hF hz).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact (hF (mem_closedBall_self hr.le)).intervalIntegrable_of_Icc zero_le_one
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    intro t ht
    exact ((dFirst_cont (h t (hsub ht))).comp (f := fun t : ℝ => (x,(t:ℂ)))
      (continuous_const.prodMk Complex.continuous_ofReal).continuousAt).continuousWithinAt
  · exact Eventually.of_forall fun t ht z hz => hC (z,t) ⟨hz,hsub ht⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t ht z hz => dFirst_has (H hz t (hsub ht))

end
end ANNS.ChapterIV.Suspension
