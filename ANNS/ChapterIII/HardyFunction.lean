module

public import ANNS.ChapterIII.HardyInterior

/-! # ANNS III.1.27. Holomorphic realization of every element of the completion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set E} {U : Set E} {r ρ : ℝ} {f g : E × W ι → ℂ}

open UniformSpace
variable [Nonempty ι] [CompactSpace ↥K] {hr : 0 < r}

def function (x : X K ι hr) : E × W ι → ℂ := realize (ev K ι hr) x

theorem function_coe (a : A K ι hr) {p : E × W ι} (hp : p ∈ K ×ˢ ball 0 r) :
    function (a : X K ι hr) p = representative a p :=
  (realize_coe _ _ _).trans (ev_eq _ hp)

theorem function_ofAnalytic (hr : 0 < r) (hf : RegularOn K r f)
    {p : E × W ι} (hp : p ∈ K ×ˢ ball 0 r) :
    function (ofAnalytic hr hf : X K ι hr) p = f p :=
  (realize_coe _ _ _).trans (ev_ofAnalytic hr hf hp)

theorem function_bound (x : X K ι hr) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    {p : E × W ι} (hp : p ∈ K ×ˢ closedBall 0 ρ) :
    ‖function x p‖ ≤ Real.sqrt (evalBoundSq ι r ρ) * ‖x‖ :=
  extendFunctional_bound (ev K ι hr p) (ev_bound hρ hρr p hp) x

theorem function_uniform {a : ℕ → A K ι hr} {x : X K ι hr}
    (ha : Tendsto (fun n ↦ (a n : X K ι hr)) atTop (𝓝 x))
    (hρ : 0 ≤ ρ) (hρr : ρ < r) :
    TendstoUniformlyOn (fun n ↦ representative (a n)) (function x) atTop
      (K ×ˢ closedBall 0 ρ) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hu := uniform_limit (e := ev K ι hr) (ev_bound hρ hρr) ha
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn p hp
  exact (ev_eq (a n) (p := p) ⟨hp.1,closedBall_subset_ball hρr hp.2⟩) ▸ hn p hp

theorem ev_locally_bounded (hU : IsOpen U) (hUK : U ⊆ K) :
    LocallyBoundedEvaluation (U ×ˢ ball 0 r) (ev K ι hr) := by
  intro p hp
  obtain ⟨ρ,hρ,hρr⟩ := exists_between (show ‖p.2‖ < r by simpa [mem_ball] using hp.2)
  refine ⟨U ×ˢ ball 0 ρ,mem_nhdsWithin_of_mem_nhds ((hU.prod isOpen_ball).mem_nhds
    ⟨hp.1,by simpa [mem_ball] using hρ⟩),Real.sqrt (evalBoundSq ι r ρ),?_⟩
  exact fun y hy ↦ ev_bound ((norm_nonneg _).trans hρ.le) hρr y
    ⟨hUK hy.1,ball_subset_closedBall hy.2⟩

theorem function_analytic [FiniteDimensional ℂ E] (x : X K ι hr) (hU : IsOpen U)
    (hUK : U ⊆ K) : AnalyticOnNhd ℂ (function x) (U ×ˢ ball 0 r) := by
  apply realize_analytic (hU.prod isOpen_ball) _ (ev_locally_bounded hU hUK)
  intro a
  apply ((representative_regular a).differentiableOn.mono
    (Set.prod_mono hUK ball_subset_closedBall)).congr
  exact fun p hp ↦ ev_eq a ⟨hUK hp.1,hp.2⟩

theorem completed_slice_regular [FiniteDimensional ℂ E] (x : X K ι hr)
    (hU : IsOpen U) (hUK : U ⊆ K) {z : E} (hz : z ∈ U) (hρr : ρ < r) :
    AnalyticOnNhd ℂ (fun w ↦ function x (z,w)) (closedBall 0 ρ) :=
  slice_regular (f := function x) ((function_analytic x hU hUK).mono
    (Set.prod_mono (Subset.refl _) (closedBall_subset_ball hρr))) hz

end ANNS.ChapterIII.Hardy
