module

public import ANNS.ChapterIII.WeightChart

/-! # ANNS III.2.113. Uniform comparison of relative weights in arbitrary overlapping frames. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Filter Set Function Atlas HolBundle HolBundle.Presentation Bundle
open Plurisubharmonic Plurisubharmonic.Representation Plurisubharmonic.Mollifier
open MeasureTheory _root_.Metric
open scoped Topology Manifold ContDiff Classical ComplexOrder ComplexConjugate

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1}
    {x y : X} {n : ℕ}

theorem coordinate_change (a b : L.Display) (ha : x ∈ a.base) (hb : x ∈ b.base) :
    ContDiffAt ℝ ∞ (b.e ∘ a.e.symm) (a.e x) := by
  have h' : a.e.symm (a.e x) ∈ b.base := by rwa [a.e.left_inv (a.source ha)]
  exact ((a.analytic (a.to_domain ha) (good_chart b.admitted
    (b.source h'))).restrictScalars (𝕜 := ℝ)).contDiffAt

theorem psh_change_bound (s : L.SingularMetric) (hp : s.Semipositive) (a b : L.Display)
    (ha : x ∈ a.base) (hb : x ∈ b.base) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, s.pshWeight a hp y ≤ s.pshWeight b hp y + ↑B := by
  let h := s.reference
  let w := fun y => h.weight a y - h.weight b y
  have hc : ContinuousAt w x := (ref_cont _ _ ha).sub (ref_cont _ _ hb)
  refine ⟨w x + 1,?_⟩
  filter_upwards [a.base.isOpen.mem_nhds ha,b.base.isOpen.mem_nhds hb,
    hc.eventually (gt_mem_nhds (lt_add_one (w x)))] with y hy hy' hlt
  rw [s.psh_transition b a hp hy' hy]
  apply add_le_add_right
  apply WithBot.coe_le_coe.mpr
  have he : w y = -Real.log (‖b.coefficient a 0 0 y‖ ^ 2) := by
    unfold w
    rw [h.weight_change b a hy' hy]
    ring
  exact he.symm.le.trans (le_of_lt hlt)

namespace WeightChart

variable (d e : WeightChart L) (s : L.SingularMetric) (hp : s.Semipositive)

include hp in
theorem raw_compare (hd : x ∈ d.region) (he : x ∈ e.region) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ j, d.raw s j y ≤ e.raw s j y + B := by
  let F := e.a.e ∘ d.a.e.symm
  have hF : ContDiffAt ℝ 1 F (d.a.e x) :=
    (coordinate_change _ _ hd.1 he.1).of_le (by simp)
  have ha := d.a.source hd.1
  have hb := e.a.source he.1
  have hx : F (d.a.e x) ∈ ball e.z e.r := by
    simp only [F,Function.comp_apply,d.a.e.left_inv ha]
    exact he.2
  obtain ⟨M,hM⟩ := psh_change_bound s hp _ _ hd.1 he.1
  have ht : Tendsto d.a.e.symm (𝓝 (d.a.e x)) (𝓝 x) := by
    simpa only [d.a.e.left_inv ha] using
      (d.a.e.continuousAt_symm (d.a.e.map_source ha)).tendsto
  have hle : ∀ᶠ z in 𝓝 (d.a.e x), (s.pshWeight d.a hp ∘ d.a.e.symm) z ≤
      (s.pshWeight e.a hp ∘ e.a.e.symm) (F z) + ↑M := by
    filter_upwards [ht.eventually hM,ht.eventually (e.a.e.open_source.eventually_mem hb)]
      with z hz hz'
    simp only [Function.comp_apply,F,e.a.e.left_inv hz']
    exact hz
  obtain ⟨B,hB⟩ := scale_change isOpen_ball (d.represents s hp) hd.2
    isOpen_ball (e.represents s hp) hx hF (d.integrable s).locallyIntegrable
    (e.integrable s).locallyIntegrable hle d.span_pos e.span_pos
  refine ⟨B,?_⟩
  filter_upwards [(d.a.e.continuousAt ha).eventually hB,d.a.e.open_source.eventually_mem ha]
    with y hy hy'
  intro j
  rw [raw_eq,raw_eq]
  simpa only [F,Function.comp_apply,d.a.e.left_inv hy'] using hy j

include hp in
theorem relative_compare (hd : x ∈ d.region) (he : x ∈ e.region) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ j, d.relative s j y ≤ e.relative s j y + C := by
  obtain ⟨B,hB⟩ := d.raw_compare e s hp hd he
  let w := fun y => s.reference.weight e.a y - s.reference.weight d.a y
  have hc : ContinuousAt w x := (ref_cont _ _ he.1).sub (ref_cont _ _ hd.1)
  refine ⟨B + (w x + 1),?_⟩
  filter_upwards [hB,hc.eventually (gt_mem_nhds (lt_add_one (w x)))] with y hy hy'
  intro j
  have ht : w y < w x + 1 := hy'
  unfold w at *
  unfold relative
  linarith [hy j]

end WeightChart

end ANNS.ChapterIII.MetricRegularization
