module

public import ANNSUedaBridge.HomogeneousLift

/-! # ANNS IV.3.7. Linearity of the polynomial construction on a fixed disc -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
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


namespace Powers
open PolynomialLift
local notation "S₀" => Line.baseSpace (B := B)

variable {n : ℕ}

def lifted (z : rows P u p n) : Cycles P A := toCycle P u h r p (cycle P u p A z)

def polynomial (n : ℕ) : rows P u p n →ₗ[ℂ] Cycles P A where
  toFun := lifted P u h r p
  map_add' z y := by
    let _ := PolynomialLift.models B (rank P u p n)
    apply Scalar.ext_cycle
    intro i j x hi hj
    unfold lifted
    rw [evaluate P u h r p _ hi hj,Scalar.entry_add _ _ _ _ hi hj,
      evaluate P u h r p _ hi hj,evaluate P u h r p _ hi hj]
    unfold entries
    rw [read_add B (basis P u p n) S₀ z y hi.2 hj.2,add_mul]
  map_smul' c z := by
    let _ := PolynomialLift.models B (rank P u p n)
    apply Scalar.ext_cycle
    intro i j x hi hj
    unfold lifted
    rw [evaluate P u h r p _ hi hj,Scalar.entry_smul _ _ _ _ hi hj,evaluate P u h r p _ hi hj]
    unfold entries
    rw [read_smul B (basis P u p n) S₀ z c hi.2 hj.2,mul_assoc,RingHom.id_apply]

def onDisc (n : ℕ) : rows P u p n →ₗ[ℂ] HOne P A :=
  (projectLinear P A).comp (polynomial P u h r p n)

theorem onDisc_apply (z : rows P u p n) :
    onDisc P u h r p n z = firstClass P u h r p (cycle P u p A z) := rfl

end Powers
end LinearTube
end
end ANNS.ChapterIV.JetTopology
