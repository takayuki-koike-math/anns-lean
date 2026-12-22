module

public import ANNSUedaBridge.ContinuousEdges
public import ANNS.ChapterIII.FiberDiscClassification

/-! # ANNS IV.1.44. On domains containing zero the Laurent coefficient is restriction to the zero section. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

variable (hz : (0:ℂ) ∈ A)

include r hz in
theorem at_zero {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f A) :
    expand A f 0 = f 0 := by
  have e := r.sum hf hz
  have q : HasSum (fun k : ℤ => expand A f k * (0 : ℂ)^k) (expand A f 0 * (0 : ℂ)^(0 : ℤ)) :=
    hasSum_single 0 (fun i hi => by rw [zero_zpow _ hi,mul_zero])
  simpa only [zpow_zero,mul_one] using q.unique e

def specialize (hz : (0:ℂ) ∈ A) (i j : P.I) :
    C(↥(P.U i ⊓ P.U j),↥(patch P A i ⊓ patch P A j)) where
  toFun x := ⟨Line.insert P u i x.val 0,insert_double P u h r p x.property.1 x.property.2 hz⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro y
    have c : Continuous (fun x : ↥(P.U i ⊓ P.U j) => (x.val,(0 : H 1))) :=
      continuous_subtypeVal.prodMk continuous_const
    exact (parametrization_regular P u (i:=i) (y:=(y.val,(0:H 1))) y.property.1).1.comp
      (f:=fun x : ↥(P.U i ⊓ P.U j) => (x.val,(0 : H 1))) c.continuousAt

def evaluateCycle (v : Cycles P A) : BaseCycles P :=
  part P u r (local_cocycle P u h r p v.property) (Overlap.untwisted_zero _)

include hz in
theorem evaluate_entry (v : Cycles P A) (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    Scalar.entry B (baseSpace (B:=B)) (evaluateCycle P u h r p v) i j x =
      Scalar.entry P.total (complex P) v i j (Line.insert P u i x 0) := by
  unfold evaluateCycle
  rw [part_value P u r _ _ hi hj]
  exact at_zero r hz ((pairwise P u h r p v.val).fiber hi hj)

end LinearTube
end
end ANNS.ChapterIV.JetTopology
