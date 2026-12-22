module

public import ANNS.ChapterIII.RegularCoordinateView

/-! # ANNS III.2.96. Absolute local volume bounds for arbitrary weighted atlases. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}
variable [TopologicalSpace X] {e : OpenPartialHomeomorph X (Model p)}
    {G : H p → H n} {D : Set X}

/-- A family of chart weights with all finite partial sums bounded by one. -/
structure Weights (e : ι → OpenPartialHomeomorph X (Model p)) (w : ι → X → ℝ) : Prop where
  continuous : ∀ i, Continuous (w i)
  compact : ∀ i, HasCompactSupport (w i)
  inside : ∀ i, tsupport (w i) ⊆ (e i).source
  nonneg : ∀ i x, 0 ≤ w i x
  partialSum : ∀ s : Finset ι, ∀ x, ∑ i ∈ s, w i x ≤ 1

namespace Weights

variable {e : ι → OpenPartialHomeomorph X (Model p)} {u : ι → X → ℝ}

theorem restricted (H : Weights e u) (s : Finset ι) (D : Set X) (x : X) :
    ∑ i ∈ s, D.indicator (u i) x ≤ 1 := by
  by_cases hx : x ∈ D
  · simpa only [indicator_of_mem hx] using H.partialSum s x
  simp [hx]

theorem volume_bound (H : Weights e u) (Q : ∀ i, View (e i) S g)
    (ha : Control A p) (hi : InjOn g S)
    (hd : IsClosed D) (hs : D ⊆ S) (hm : MapsTo g D (A ∩ closedBall x r)) (hr : 0 ≤ r) :
    Summable (fun i => (Q i).sheet.mass (D.indicator (u i))) ∧
      (∑' i, (Q i).sheet.mass (D.indicator (u i))) ≤ ha.rate * r^(p*2) := by
  have hb (i) := (Q i).bounded_weight (H.continuous i) (H.compact i)
    (H.inside i) (H.nonneg i) hd hs
  refine ha.total_mass (fun i => (Q i).sheet) (fun i => D.indicator (u i)) (x := x)
    hi hr (fun i => (hb i).accepts) (fun i => (hb i).finite) ?_
    (fun s z _ => H.restricted s D z)
  exact fun _ _ _ he => hm (Classical.byContradiction fun h => he (indicator_of_notMem h _))

end Weights

end ANNS.ChapterIII.RegularIntegration

