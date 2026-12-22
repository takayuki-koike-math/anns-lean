module

public import ANNSUedaBridge.ZeroSpecialization

/-! # ANNS IV.1.44. Continuous linear restriction of Čech cocycles to the zero section. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 525000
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

def atZero (hz : (0:ℂ) ∈ A) : Cycles P A →ₗ[ℂ] BaseCycles P where
  toFun := evaluateCycle P u h r p
  map_add' v w := by
    apply Scalar.ext_cycle B (baseSpace (B:=B))
    intro i j x hi hj
    have b := insert_double P u h r p hi hj hz
    rw [Scalar.entry_add B _ _ _ hi hj,
      evaluate_entry P u h r p hz v hi hj,evaluate_entry P u h r p hz w hi hj,
      evaluate_entry P u h r p hz (v+w) hi hj,Scalar.entry_add _ _ _ _ b.1 b.2]
  map_smul' z v := by
    apply Scalar.ext_cycle B (baseSpace (B:=B))
    intro i j x hi hj
    have b := insert_double P u h r p hi hj hz
    rw [RingHom.id_apply,Scalar.entry_smul B _ _ _ hi hj,
      evaluate_entry P u h r p hz v hi hj,evaluate_entry P u h r p hz (z • v) hi hj,
      Scalar.entry_smul _ _ _ _ b.1 b.2]

theorem atZero_continuous :
    let _ := cycleTopology P A
    let _ := baseTopology P
    Continuous (atZero P u h r p hz) := by
  let _ := cycleTopology P A
  let _ := baseTopology P
  apply Scalar.cycle_continuous B _
  intro i j
  have t := (ContinuousMap.continuous_precomp (specialize P u h r p hz i j)).comp
    (edge_continuous P.total (complex P) (U:=patch P A) i j)
  apply t.congr
  intro v
  apply ContinuousMap.ext
  intro x
  have b := insert_double P u h r p x.property.1 x.property.2 hz
  exact ((Scalar.entry_eq P.total (complex P) v b.1 b.2).symm.trans
    (evaluate_entry P u h r p hz v x.property.1 x.property.2).symm).trans
      (Scalar.entry_eq B _ _ x.property.1 x.property.2)

end LinearTube
end
end ANNS.ChapterIV.JetTopology
