module

public import ANNS.ChapterIII.NadelRecenter
public import ANNS.ChapterIII.CompletePshMetric
public import ANNS.ChapterIII.SmoothOnWindow

/-! # ANNS III.2.134. Euclidean Levi form as a global metric in one chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)


open Atlas Atlas.Pure Plurisubharmonic

open Fundamental Fundamental.Metric Plurisubharmonic.Chain Plurisubharmonic.Strict
open OneOne
open scoped ComplexOrder
variable {b : A.Pure n} {d : OpenPartialHomeomorph X (H n)}
    (hd : A.Admits ⟨n,d⟩) (hs : ∀ y,y ∈ d.source) {f : H n → ℝ}

include hd hs in
theorem realC_of_chart (hf : ContDiffOn ℝ ∞ f d.target) :
    A.RealCOn ∞ (f ∘ d) univ := by
  intro y _
  apply (realC_iff hd (hs y)).mpr
  apply (hf.contDiffAt (d.open_target.mem_nhds (d.map_source (hs y)))).congr_of_eventuallyEq
  filter_upwards [d.open_target.eventually_mem (d.map_source (hs y))] with z hz
  exact congrArg f (d.right_inv hz)

include hd hs in
theorem square_in_chart (b : A.Pure n) {z : H n} (hz : z ∈ d.target) :
    b.matrixIn (globalLevi b (Strict.square ∘ d)) d z = 1 := by
  rw [globalLevi_chart (realC_of_chart hd hs smooth_square.contDiffOn) hd hz]
  refine Eq.trans (PotentialCurrent.same_hessian (g := Strict.square) ?_) (matrix_square z)
  filter_upwards [d.open_target.eventually_mem hz] with y hy
  exact congrArg Strict.square (d.right_inv hy)

def euclideanMetric (b : A.Pure n) : Fundamental.Metric b := by
  have hf := realC_of_chart hd hs smooth_square.contDiffOn
  refine ⟨globalLevi b (Strict.square ∘ d),?_,?_⟩
  · intro y
    have hz := d.map_source (hs y)
    have he := square_in_chart hd hs b hz
    rw [matrixIn,d.left_inv (hs y)] at he
    apply (Sylvester.posDef_pull _ (b.toPoint_ne hd hz)).mp
    rw [he]
    exact Matrix.PosDef.one
  intro e he z hz i j
  have hu := (realC_iff he (e.map_target hz)).mp (hf _ trivial)
  change ContDiffAt ℝ ∞ ((Strict.square ∘ d) ∘ e.symm) (e (e.symm z)) at hu
  rw [e.right_inv hz] at hu
  apply (hessian_smooth hu i j).congr_of_eventuallyEq
  filter_upwards [globalLevi_near hf he hz] with t ht
  exact congrArg (fun M : OneOne.Mat n ↦ M i j) ht

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
