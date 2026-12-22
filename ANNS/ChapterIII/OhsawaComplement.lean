module

public import ANNS.ChapterIII.OhsawaDivisorEnd
public import ANNS.ChapterIII.ConnectedComplement

/-! # ANNS III.2.196. Connectedness and noncompactness of the complement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open ComplexGeometry.AnalyticGeometry
open Cartier Cartier.Twist
variable [T2Space X] [SecondCountableTopology X]
variable {D : Weil.Divisor A.object} (hD : Weil.Effective D)
variable (h : (divisorLine A D).data.Metric) (g : Fundamental.Metric b)
local notation "M₀" => outside A D
local notation "b₀" => Atlas.open_pure b (outside A D)

include hD in
theorem outside_dense : Dense (outside A D : Set X) := by
  intro x
  apply mem_closure_iff_frequently.mpr
  exact (DivisorMetric.nondegenerate_section _ (effectiveCartier hD) x).mono
    (fun y hy hz => hy ((divisor_zeros hD y).mpr hz))

include hD in
theorem outside_connected [ConnectedSpace X] : ConnectedSpace ↥(outside A D) := by
  have ht : Weil.support D ≠ univ := by
    obtain ⟨x,hx⟩ := (outside_dense hD).nonempty
    exact fun m => hx (m.ge (mem_univ x))
  let _ : ConnectedSpace A.object.space := ‹ConnectedSpace X›
  exact isConnected_iff_connectedSpace.mp
    (Components.manifold_complement A.manifold
      (Weil.analytic_support (example_2_31_i A.manifold) D) ht).2.2

include hD in
theorem outside_noncompact (p : D ≠ 0) : NoncompactSpace ↥(outside A D) := by
  constructor
  intro r
  have h : IsCompact (outside A D : Set X) := by
    convert r.image (continuous_subtypeVal (p := fun x => x ∈ outside A D)) using 1
    rw [image_univ,Subtype.range_coe]
  have e : (outside A D : Set X) = univ := by
    exact eq_univ_iff_forall.mpr fun x => h.isClosed.closure_eq.le (outside_dense hD x)
  apply p
  apply (Weil.support_empty _).mp
  exact eq_empty_of_forall_notMem fun x hx => e.ge (mem_univ x) hx

end ANNS.ChapterIII.Ohsawa

