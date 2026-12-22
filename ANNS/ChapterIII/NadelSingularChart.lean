module

public import ANNS.ChapterIII.NadelChartRegularization
public import ANNS.ChapterIII.PshAtlasIntegrability

/-! # ANNS III.2.134. The psh representative on a full chart defines a locally integrable correction -/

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

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
open HodgeVolume Atlas Atlas.Pure
open OneOne Bidegree.FiberHodge
open scoped ComplexOrder
open Matrix
variable {b : A.Pure n} (g : Fundamental.Metric b)
    {d : OpenPartialHomeomorph X (H n)} (hd : A.Admits ⟨n,d⟩)
    (hs : ∀ y,y ∈ d.source) (e : P.Frame ⊤)

open Plurisubharmonic
variable {f : H n → ℝ} {w : H n → WithBot ℝ} {F : ℕ → H n → ℝ}
    (hu : Representation.RepOn d.target f w)

include hd hs hu in
theorem psh_ambient : A.PshOn (w ∘ d) univ := by
  intro y _
  apply (psh_iff hd (hs y)).mpr
  refine ⟨_,d.open_target,d.map_source (hs y),hu.psh.congr d.open_target ?_⟩
  exact fun z hz ↦ congrArg w (d.right_inv hz).symm

include hs hu in
theorem finite_ambient (y : X) : y ∈ closure {x | (w ∘ d) x ≠ ⊥} := by
  apply (closure_coords (a := ⟨n,d⟩) (hs y)).mp
  apply dense_finite d.open_target (μ := volume) _ (d.map_source (hs y))
  filter_upwards [ae_restrict_mem d.open_target.measurableSet,hu.ae] with z hz he
  change w (d (d.symm z)) ≠ ⊥
  rw [d.right_inv hz,he]
  exact WithBot.coe_ne_bot

include hd hs hu in
theorem chart_integrable (a : P.Display) :
    LocallyIntegrableOn (Plurisubharmonic.realValue (w ∘ d) ∘ a.e.symm) a.domain volume := by
  intro z hz
  have ht := a.e.map_target hz.1
  have hc := (closure_coords (a := a.chart) ht).mpr (finite_ambient hs hu _)
  rw [show a.chart.e (a.chart.e.symm z) = z from a.e.right_inv hz.1] at hc
  obtain ⟨W,hw,_,_,hi⟩ := (psh_coords a.admitted (psh_ambient hd hs hu)).local_ball volume
    (open_coords _ isOpen_univ) (z := z) ⟨hz.1,trivial⟩ hc
  exact ⟨W,mem_nhdsWithin_of_mem_nhds hw,hi⟩

def from_chart (hu : Representation.RepOn d.target f w) : P.SingularMetric where
  reference := fullLine hd hs e (fun _ ↦ 0) contDiffOn_const
  correction := Plurisubharmonic.realValue (w ∘ d)
  integrable := chart_integrable hd hs hu

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
