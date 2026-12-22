module

public import ANNS.ChapterIII.OhsawaWeakField

/-! # ANNS III.2.196. Simultaneous convergence of all distribution coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {Ω : Opens (H n)}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem control_field (S : V →ₗ[ℂ] Bidegree.Field (Current Ω) n)
    (d : ∀ v, S v ∈ Bidegree.forms (Current Ω) n p q) :
    CountableControl (fun x y : ℕ → V =>
      ∃ T ∈ Bidegree.forms (Current Ω) n p q, WeakField (fun i => S (seriesSum x y i)) T) := by
  let L (j : Positivity.Index p n × Positivity.Index q n) := (readCoeff j.1 j.2).comp S
  have hc := control_all _ (fun j => (control_distributions Ω).pull (L j))
  apply hc.imp
  intro x y h
  choose a ha using h
  refine ⟨_,write_mem (fun J K => a (J,K)),weak_reconstruct _ (fun i => d _) _ ?_⟩
  intro J K φ
  change Tendsto (fun i => L (J,K) (seriesSum x y i) φ) _ _
  simp only [series_map]
  exact ha (J,K) φ

end ANNS.ChapterIII.Ohsawa.ClosedRange
