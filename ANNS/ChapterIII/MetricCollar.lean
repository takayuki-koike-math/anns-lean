module

public import ANNS.ChapterIII.MetricWeightCover
public import ANNS.ChapterIII.DisplayPlateau
public import ANNS.ChapterIII.SoftLevi

/-! # ANNS III.2.113. A fixed smooth penalty at the edge of each window. -/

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

structure Assembly (s : L.SingularMetric) extends Windows L where
  B : WeightChart L → ℝ
  nonneg : ∀ i, 0 ≤ B i
  major : ∀ i, ∀ x ∈ closure (U i), ∃ k, x ∈ D k ∧
    ∀ j, i.relative s j x ≤ k.relative s j x + B i
  gap : WeightChart L → X → ℝ
  continuous : ∀ i, Continuous (gap i)
  smoothGap : ∀ i (a : L.Display), ∀ z ∈ a.domain, ContDiffAt ℝ ∞ (gap i ∘ a.e.symm) z
  core : ∀ i, ∀ x ∈ D i, gap i x = 0
  outside : ∀ i, ∀ x ∉ U i, gap i x = 1

theorem assemble [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)
    (s : L.SingularMetric) (hp : s.Semipositive) : Nonempty (Assembly s) := by
  let := b.charted
  let := b.real ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  obtain ⟨w⟩ := windows L
  choose B hB hb using fun i => w.bound i s hp
  choose f hf hs _ using fun i => exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,H n) (n := ⊤) (isClosed_closure (s := w.D i))
      (show closure (w.D i) ⊆ interior (w.U i) by rw [(w.outer i).interior_eq]; exact w.buffer i)
  refine ⟨⟨w,B,hB,hb,fun i x => 1 - f i x,
    fun i => continuous_const.sub (f i).contMDiff.continuous,?_,?_,?_⟩⟩
  · intro i a z hz
    exact contDiffAt_const.sub
      (Hodge.smooth_on_chart b (f i).contMDiff (c := a.e) a.admitted hz.1)
  · intro i x hx
    have he := ((hf i).filter_mono (nhds_le_nhdsSet (subset_closure hx))).self_of_nhds
    exact sub_eq_zero.mpr he.symm
  intro i x hx
  rw [hs i x hx,sub_zero]

namespace Assembly

variable {s : L.SingularMetric} (a : Assembly s) (i : WeightChart L)

/-- The fourth power makes both the first and second jets vanish at all zeros
even when the zero is a boundary point of a core. -/
def penalty (x : X) : ℝ := (a.B i + 4) * (a.gap i x)^4

theorem penalty_cont : Continuous (a.penalty i) :=
  continuous_const.mul ((a.continuous i).pow _)

theorem penalty_smooth (d : L.Display) {z : H d.dim} (hz : z ∈ d.domain) :
    ContDiffAt ℝ ∞ (a.penalty i ∘ d.e.symm) z :=
  contDiffAt_const.mul ((a.smoothGap i d z hz).pow _)

theorem penalty_nn (x : X) : 0 ≤ a.penalty i x :=
  mul_nonneg (add_nonneg (a.nonneg i) (by norm_num)) (by positivity)

theorem penalty_zero (hx : x ∈ a.D i) : a.penalty i x = 0 := by
  simp [penalty,a.core i x hx]

theorem penalty_zero_iff : a.penalty i x = 0 ↔ a.gap i x = 0 := by
  have h : a.B i + 4 ≠ 0 := by linarith [a.nonneg i]
  simp [penalty,h]

theorem penalty_large (hx : x ∉ a.U i) :
    ∀ᶠ y in 𝓝 x, a.B i + 2 ≤ a.penalty i y := by
  have h : a.B i + 2 < a.penalty i x := by
    simp only [penalty,a.outside i x hx,one_pow,mul_one]
    linarith
  exact ((a.penalty_cont i).continuousAt.eventually (lt_mem_nhds h)).mono
    (fun _ hy => le_of_lt hy)

def part (j : ℕ) (x : X) := i.relative s j x - a.penalty i x

theorem part_cont (j : ℕ) (hx : x ∈ a.U i) : ContinuousAt (a.part i j) x :=
  (i.relative_cont s j (a.in_region i hx)).sub (a.penalty_cont i).continuousAt

theorem part_anti (hp : s.Semipositive) (hx : x ∈ a.U i) :
    Antitone (fun j => a.part i j x) :=
  fun _ _ hij => sub_le_sub_right (i.relative_anti s hp (a.in_region i hx) hij) _

theorem beaten (hy : y ∈ a.U i) (hl : a.B i + 2 ≤ a.penalty i y) :
    ∃ k, y ∈ a.D k ∧ ∀ j, a.part i j y + width j ≤ a.part k j y := by
  obtain ⟨k,hk,h⟩ := a.major i y (subset_closure hy)
  refine ⟨k,hk,fun j => ?_⟩
  unfold part
  rw [a.penalty_zero k hk]
  linarith [h j, width_le j]

end Assembly

end ANNS.ChapterIII.MetricRegularization

