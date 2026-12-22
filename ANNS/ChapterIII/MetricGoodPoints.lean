module

public import ANNS.ChapterIII.MetricLocalChoice
public import ANNS.ChapterIII.DisplayNullTransfer

/-! # ANNS III.2.113. Almost everywhere convergence, simultaneously for the charts at the center. -/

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
open HolBundle.Presentation.Hodge
open HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem relative_ae (s : L.SingularMetric) (i : WeightChart L) :
    ∀ᵐ x ∂dV g, x ∈ i.region →
      Tendsto (fun j => i.relative s j x) atTop (𝓝 (s.correction x)) := by
  suffices h : ∀ᵐ x ∂(dV g).restrict (i.a.base : Set X), x ∈ i.region →
        Tendsto (fun j => i.relative s j x) atTop (𝓝 (s.correction x)) by
    filter_upwards [(ae_restrict_iff' i.a.base.isOpen.measurableSet).mp h] with x hx
    exact fun h' => hx h'.1 h'
  apply display_ae
  filter_upwards [ae_restrict_of_ae (tendsto_ae (i.integrable s).locallyIntegrable),
    ae_restrict_mem i.a.domain.isOpen.measurableSet] with z hz hz'
  intro hx
  have h := hz.comp (radius_tendsto i.span_pos)
  have hin : z ∈ closedBall i.z i.R := by
    have hb : i.a.e (i.a.e.symm z) ∈ ball i.z i.r := hx.2
    rw [i.a.e.right_inv hz'.1] at hb
    exact closedBall_subset_closedBall i.lt.le (ball_subset_closedBall hb)
  have he : i.truncated s z = s.correction (i.a.e.symm z) + s.reference.weight i.a (i.a.e.symm z) :=
    indicator_of_mem hin _
  rw [he] at h
  simp only [WeightChart.relative, WeightChart.raw_eq, i.a.e.right_inv hz'.1]
  simpa only [add_sub_cancel_right,Function.comp_def] using
    h.sub_const (s.reference.weight i.a (i.a.e.symm z))

omit [MeasurableSpace X] [BorelSpace X] in
theorem countable_windows {ι : Type} (U : ι → Set X) (h : LocallyFinite U) :
    {i | (U i).Nonempty}.Countable := by
  apply (Set.countable_iUnion (fun n =>
    (h.finite_nonempty_inter_compact (isCompact_compactCovering X n)).countable)).mono
  rintro i ⟨x,hx⟩
  have ht : x ∈ ⋃ n, compactCovering X n := by rw [iUnion_compactCovering]; trivial
  obtain ⟨n,hn⟩ := mem_iUnion.mp ht
  exact mem_iUnion.mpr ⟨n,x,hx,hn⟩

namespace Assembly

variable {s : L.SingularMetric} (a : Assembly s)

def Regular (x : X) : Prop :=
  ∀ i ∈ a.indices x, Tendsto (fun j => i.relative s j x) atTop (𝓝 (s.correction x))

theorem regular_ae : ∀ᵐ x ∂dV g, a.Regular x := by
  have h : ∀ᵐ x ∂dV g, ∀ i ∈ {i | (a.U i).Nonempty}, x ∈ i.region →
      Tendsto (fun j => i.relative s j x) atTop (𝓝 (s.correction x)) :=
    (ae_ball_iff (countable_windows _ a.locally)).mpr fun i _ => relative_ae g s i
  filter_upwards [h] with x hx
  intro i hi
  exact hx i ⟨x,a.mem_indices.mp hi⟩ (a.in_region _ (a.mem_indices.mp hi))

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem part_limit (h : a.Regular x) {i : WeightChart L} (hi : i ∈ a.indices x) :
    Tendsto (fun j => a.part i j x) atTop (𝓝 (s.correction x - a.penalty i x)) :=
  (h i hi).sub_const _

theorem combined_limit (h : a.Regular x) :
    Tendsto (fun j => a.combined j x) atTop (𝓝 (s.correction x)) := by
  obtain ⟨k,hk⟩ := a.cover x
  let v := fun i => s.correction x - a.penalty i x
  have he : v k = s.correction x := by simp [v,a.penalty_zero k hk]
  rw [← he]
  refine finSoft_limit (w := fun j i => a.part i j x)
    (a.mem_indices.mpr (a.in_upper k hk)) (fun _ hi => a.part_limit h hi) ?_
  intro i _
  rw [he]
  exact sub_le_self _ (a.penalty_nn _ _)

end Assembly

end ANNS.ChapterIII.MetricRegularization

