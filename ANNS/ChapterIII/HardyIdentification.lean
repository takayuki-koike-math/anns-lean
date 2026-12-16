module

public import ANNS.ChapterIII.HardyFunction

/-! # ANNS III.1.27. Compatibility of boundary coefficients and interior power series -/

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

variable [FiniteDimensional ℂ E]

theorem trace_interior (x : X K ι hr) (hU : IsOpen U) (hUK : U ⊆ K)
    {z : E} (hz : z ∈ U) (hρ : 0 < ρ) (hρr : ρ < r) (a : ι → ℕ) :
    coefficient ρ a (trace hρ.le (completed_slice_regular x hU hUK hz hρr)) =
      coefficient r a (toSlices K ι hr x ⟨z,hUK hz⟩) := by
  obtain ⟨b,hb⟩ := dense_sequence x
  let y : K := ⟨z,hUK hz⟩
  let f := fun n ↦ slice_regular (representative_regular (b n)) (hUK hz)
  let g (n : ℕ) := boundary hρ.le ((f n).mono (closedBall_subset_closedBall hρr.le))
  let G := boundary hρ.le (completed_slice_regular x hU hUK hz hρr)
  have hg : Tendsto g atTop (𝓝 G) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (function_uniform hb hρ.le hρr) ε hε]
      with n hn t using hn (z,ρ • t.val) ⟨hUK hz,sphere_mem hρ.le t⟩
  have hout : Tendsto (fun n ↦ (b n).val y) atTop (𝓝 (toSlices K ι hr x y)) :=
    (slices_uniform hb).tendsto_at y
  have he (n : ℕ) : trace hr.le (f n) = (b n).val y :=
    congrArg (fun u : A K ι hr ↦ u.val y) (ofAnalytic_representative (b n))
  refine tendsto_nhds_unique
    ((((coefficient ρ a).comp (traceL ρ)).continuous.tendsto G).comp hg)
    ((((coefficient r a).continuous.tendsto _).comp hout).congr' ?_)
  exact Eventually.of_forall fun n ↦ (congrArg (coefficient r a) (he n).symm).trans
    (trace_shrink hρ hρr.le (f n) a).symm

theorem coefficient_function (x : X K ι hr) (hU : IsOpen U) (hUK : U ⊆ K)
    {z : E} (hz : z ∈ U) {P : FormalMultilinearSeries ℂ (W ι) ℂ}
    (hP : HasFPowerSeriesAt (fun w ↦ function x (z,w)) P 0) (a : ι → ℕ) :
    coefficient r a (toSlices K ι hr x ⟨z,hUK hz⟩) = coefficients P a := by
  rw [← trace_interior x hU hUK hz (half_pos hr) (half_lt_self hr) a]
  exact trace_coefficient (half_pos hr) _ hP a

omit [FiniteDimensional ℂ E] [CompactSpace ↥K] in
theorem hilbert_ext (hr : 0 < r) {u v : L2 ι} (hu : u ∈ hilbert ι r) (hv : v ∈ hilbert ι r)
    (h : ∀ a, coefficient r a u = coefficient r a v) : u = v := by
  apply sub_eq_zero.mp
  refine hilbert_ext_zero hr ((hilbert ι r).sub_mem hu hv) ?_
  intro a
  exact ((coefficient r a).map_sub u v).trans (sub_eq_zero.mpr (h a))

theorem equal_interior (hU : IsOpen U) (hUK : U ⊆ K)
    {x y : X K ι hr} (e : EqOn (function x) (function y) (U ×ˢ ball 0 r)) {p : E} (hp : p ∈ U) :
    boundary (half_pos hr).le (completed_slice_regular x hU hUK hp (half_lt_self hr)) =
    boundary (half_pos hr).le (completed_slice_regular y hU hUK hp (half_lt_self hr)) := by
  apply ContinuousMap.ext
  intro t
  change function x (p,(r/2) • t.val) = function y (p,(r/2) • t.val)
  exact e (x := (p,(r/2) • t.val))
    ⟨hp,closedBall_subset_ball (half_lt_self hr) (sphere_mem (half_pos hr).le t)⟩

theorem equal_slice (hU : IsOpen U) (hUK : U ⊆ K)
    {x y : X K ι hr} (e : EqOn (function x) (function y) (U ×ˢ ball 0 r)) {p : E} (hp : p ∈ U) :
    toSlices K ι hr x ⟨p,hUK hp⟩ = toSlices K ι hr y ⟨p,hUK hp⟩ := by
  let v : K := ⟨p,hUK hp⟩
  have he := equal_interior hU hUK e hp
  refine hilbert_ext (hr := hr) (slices_mem x v) (slices_mem y v) ?_
  intro a
  exact (trace_interior x hU hUK hp (half_pos hr) (half_lt_self hr) a).symm.trans
    ((congrArg (coefficient (r/2) a) (congrArg (traceL (r/2)) he)).trans
      (trace_interior y hU hUK hp (half_pos hr) (half_lt_self hr) a))

theorem function_injective_on (hU : IsOpen U) (hUK : U ⊆ K) (hK : K ⊆ closure U)
    {x y : X K ι hr} (e : EqOn (function x) (function y) (U ×ˢ ball 0 r)) : x = y := by
  apply toSlices_injective
  ext z : 1
  refine ((denseRange_inclusion_iff hUK).mpr hK).induction_on z
    (isClosed_eq (toSlices K ι hr x).continuous (toSlices K ι hr y).continuous) ?_
  rintro ⟨p,hp⟩
  exact equal_slice hU hUK e hp

theorem remark_1_27 (hU : IsOpen U) [CompactSpace ↥(closure U)] :
    (∀ x : X (closure U) ι hr, AnalyticOnNhd ℂ (function x) (U ×ˢ ball 0 r)) ∧
      (∀ x y : X (closure U) ι hr, EqOn (function x) (function y) (U ×ˢ ball 0 r) → x = y) :=
  ⟨fun x ↦ function_analytic x hU subset_closure,
    fun _ _ ↦ function_injective_on hU subset_closure (Subset.refl _)⟩

end ANNS.ChapterIII.Hardy
