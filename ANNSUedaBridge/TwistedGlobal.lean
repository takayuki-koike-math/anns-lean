module

public import ANNSUedaBridge.TwistedValues
public import ANNS.ChapterIII.FlatLineCohomology
public import ANNS.ChapterIII.SerreSheafGroup

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Degree-zero cohomology of the twisted sheaf and its families in local frames -/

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
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
namespace TwistSections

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
open UedaEstimate UedaEstimate.Bundle
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable (B : ComplexGeometry.Atlas X) {a : Edges U Torus}
variable {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i))
variable {W : Opens X} {i j k : I} {s : I → X → ℂ} {l m : I → I → X → ℂ}
variable (hu : iSup U = ⊤) (ha : Closed a)

abbrev vectors (hu : iSup U = ⊤) (ha : Closed a) := ↥((Twist.glue B hu ha).tuples ⊤)

scoped instance scalar (hu : iSup U = ⊤) (ha : Closed a) : Module ℂ (vectors B hu ha) :=
  Module.compHom _ B.object.scalar

def sections (hu : iSup U = ⊤) (ha : Closed a) :
    Serre.Group B (Twist.sheaf B hu ha) 0 ≃ₗ[ℂ] vectors B hu ha :=
  FlatLine.in_degree_zero (X:=B.object) (Twist.sheaf B hu ha)

def coeffs (z : vectors B hu ha) (i : I) := ComplexGeometry.Atlas.extend (A:=B)
  (W:=⊤ ⊓ U i) (z.val i)

theorem coeffs_at (z : vectors B hu ha) (i : I) (x : X) (h : x ∈ U i) :
    coeffs B hu ha z i x = B.object.value (U:=⊤ ⊓ U i) ⟨x,trivial,h⟩ (z.val i) :=
  by
    rw [ComplexGeometry.Atlas.value (A:=B)]
    exact ComplexGeometry.Atlas.extend_eq (A:=B) (W:=⊤ ⊓ U i) (z.val i) ⟨x,trivial,h⟩

theorem hol (z : vectors B hu ha) : Hol B U (coeffs B hu ha z) :=
  fun i _ hi => ComplexGeometry.Atlas.extend_good (A:=B) (W:=⊤ ⊓ U i) (z.val i) ⟨trivial,hi⟩

theorem glue_value (hi : W ≤ U i) (hj : W ≤ U j) (x : W) :
    B.object.value x ((Twist.glue B hu ha).g i j hi hj) = transition a i j x.val := by
  rw [← Descent.Atlas.coeff_g]
  exact Twist.coeff_value B _ hu (Twist.presented B hu ha) hi hj x

end TwistSections
end
end ANNS.ChapterIV.JetTopology
