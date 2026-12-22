module

public import ANNSUedaBridge.TubeOpen

/-! # ANNS IV.1.38. Compact containment and the intersection of the closed patches. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)
namespace Shrinking
variable {p : X}

namespace Tube
variable (T : Tube C)

variable [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] [T2Space X]

theorem closure_subset (n : ℕ) : closure (T.patch n : Set X) ⊆ T.carrier :=
  closure_minimal (T.subset n) T.compact.isClosed

theorem compact_closure (n : ℕ) : IsCompact (closure (T.patch n : Set X)) :=
  T.compact.of_isClosed_subset isClosed_closure (T.closure_subset n)

theorem bounds (hx : x ∈ closure (T.patch n : Set X)) :
    ‖T.shift x‖ ≤ T.radius n ∧ ‖T.f x‖ ≤ delta n := by
  have hx' := T.closure_subset n hx
  have h := mem_closure_iff_frequently.mp hx
  constructor
  · by_contra! ha
    have he := (T.hol_shift hx').continuousAt.norm.eventually (lt_mem_nhds ha)
    obtain ⟨y,hy,hz⟩ := (h.and_eventually he).exists
    exact (lt_asymm ((T.mem n).mp hy).2.1 hz)
  · by_contra! ha
    have he := (T.hol x hx').continuousAt.norm.eventually (lt_mem_nhds ha)
    obtain ⟨y,hy,hz⟩ := (h.and_eventually he).exists
    exact (lt_asymm ((T.mem n).mp hy).2.2 hz)

theorem smaller (h : n < m) : closure (T.patch m : Set X) ⊆ T.patch n := by
  intro y hy
  obtain ⟨ha,hb⟩ := T.bounds hy
  exact (T.mem n).mpr ⟨T.closure_subset _ hy,ha.trans_lt (T.radius_strict h),
    hb.trans_lt (delta_strict h)⟩

theorem antitone : Antitone T.patch := by
  intro n m h
  rcases h.eq_or_lt with rfl | hl
  · exact le_rfl
  exact fun _ hx => T.smaller hl (subset_closure hx)

theorem limit_subset : (⋂ n,closure (T.patch n : Set X)) ⊆ C := by
  intro x hx
  have h := mem_iInter.mp hx
  apply (T.zeros x (T.closure_subset 0 (h 0))).mp
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds delta_zero
    (Eventually.of_forall fun n => (T.bounds (h n)).2))

end Tube
end Shrinking

end
end ANNS.ChapterIV.JetTopology
