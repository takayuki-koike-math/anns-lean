module

public import ANNS.ChapterIII.RegularMassMajorant

/-! # ANNS III.2.96. Finite sums of majorants with their total masses. -/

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
open OrientedAtlasIntegral
variable {e : ι → OpenPartialHomeomorph X (Model p)} {u : ι → X → ℝ}
  {P Q : ι → Model p → ℝ} {b : ι → Model p → ℂ} {M : ℝ}

namespace Majorant

def total (P : ι → Model p → ℝ) := ∑' i, ∫ z, P i z

theorem total_add (hp : Majorant P) (hq : Majorant Q) :
    total (fun i z => P i z + Q i z) = total P + total Q := by
  unfold total
  simp_rw [integral_add (hp.finite _) (hq.finite _)]
  exact hp.series.tsum_add hq.series

theorem total_scale (P : ι → Model p → ℝ) (M : ℝ) :
    total (fun i z => M * P i z) = M * total P := by
  unfold total
  simp_rw [integral_const_mul]
  exact tsum_mul_left

theorem finset {κ : Type} (U : κ → ι → Model p → ℝ)
    (hu : ∀ j, Majorant (U j)) (S : Finset κ) :
    Majorant (fun i z => ∑ j ∈ S, U j i z) ∧
      total (fun i z => ∑ j ∈ S, U j i z) = ∑ j ∈ S, total (U j) := by
  induction S using Finset.induction_on with
  | empty => simp [total,zero]
  | insert j S hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ⟨(hu j).add ih.1, ((hu j).total_add ih.1).trans (congrArg (_ + ·) ih.2)⟩

end Majorant

end ANNS.ChapterIII.RegularIntegration
