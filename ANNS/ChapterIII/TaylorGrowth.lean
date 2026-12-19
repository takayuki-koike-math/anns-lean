module

public import ANNS.ChapterIII.LelongLevelClosed
public import ANNS.ChapterIII.InitialDirection
public import ANNS.ChapterIII.LogSumPoles

/-! # ANNS III.2.102. Sharp Taylor growth from powers of the maximal ideal via III.2.61 and the Oka germ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder Poles
open scoped ENat Weierstrass
variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] {k m : ℕ} {f : E → ℂ}

theorem taylor_bound_zero (hf : AnalyticAt ℂ f 0) (h : (k:ℕ∞) ≤ pointOrder (ofFun f hf)) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ z in 𝓝 (0:E), ‖f z‖ ≤ C * ‖z‖ ^ k := by
  obtain ⟨P,hP⟩ := hf
  have hz := (mem_iff_series hP).mp (maximal_power.mp h)
  have hS (z : E) : P.partialSum k z = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hz i (Finset.mem_range.mp hi) z
  obtain ⟨C,hC,hb⟩ := (hP.isBigO_sub_partialSum_pow k).exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hb.bound] with z h'
  simpa only [zero_add,hS,sub_zero,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using h'

theorem taylor_bound (hf : AnalyticAt ℂ f x) (h : (k:ℕ∞) ≤ pointOrder (Oka.germAt f x hf)) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ z in 𝓝 x, ‖f z‖ ≤ C * ‖z-x‖ ^ k := by
  unfold Oka.germAt at h
  obtain ⟨C,hC,hb⟩ := taylor_bound_zero _ h
  have ht : Tendsto (fun y ↦ y-x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 x)).sub_const x
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually hb] with y hy
  simpa only [sub_add_cancel] using hy

theorem nonzero_direction [Nontrivial E] {a : HolGerm E} (ha : pointOrder a = k) :
    ∃ v : E,v ≠ 0 ∧ radial a v = k := by
  obtain ⟨g,hg,hn,he⟩ := initial_nonzero ha
  by_contra! h
  have hh (v : E) (hv : v ≠ 0) : g v = 0 := by
    by_contra hv'
    exact h _ hv (he _ hv')
  have ht : Tendsto g (𝓝[≠] (0:E)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun v hv ↦ (hh v hv).symm)
  have h0 := tendsto_nhds_unique hg.continuousAt.continuousWithinAt ht
  apply hn
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun v ↦ ?_
  change g v = 0
  by_cases hv : v = 0
  · exact hv.symm ▸ h0
  exact hh v hv

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
