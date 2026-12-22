module

public import ANNSUedaBridge.TwistedGlobal

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Local coordinates separate global sections and respect the scalar action -/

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

theorem coeffs_ext {z y : vectors B hu ha}
    (e : ∀ i x,x ∈ U i → coeffs B hu ha z i x = coeffs B hu ha y i x) : z = y := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext p
  have w := e i p.val p.property.2
  rw [coeffs_at B hu ha z i _ p.property.2,coeffs_at B hu ha y i _ p.property.2,
    ComplexGeometry.Atlas.value (A:=B),ComplexGeometry.Atlas.value (A:=B)] at w
  exact w

theorem coeffs_add (z y : vectors B hu ha) (i : I) (x : X) (h : x ∈ U i) :
    coeffs B hu ha (z+y) i x = coeffs B hu ha z i x + coeffs B hu ha y i x := by
  rw [coeffs_at B hu ha _ _ _ h,coeffs_at B hu ha _ _ _ h,coeffs_at B hu ha _ _ _ h,
    Submodule.coe_add,Pi.add_apply,map_add]

theorem coeffs_smul (c : ℂ) (z : vectors B hu ha) (i : I) (x : X) (h : x ∈ U i) :
    coeffs B hu ha (c • z) i x = c * coeffs B hu ha z i x := by
  rw [coeffs_at B hu ha _ _ _ h,coeffs_at B hu ha _ _ _ h]
  rw [ComplexGeometry.Atlas.value (A:=B),ComplexGeometry.Atlas.value (A:=B)]
  rfl

end TwistSections
end
end ANNS.ChapterIV.JetTopology
