module

public import ANNSUedaBridge.TwistedGlobal

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Exact gluing law for a section of a line bundle defined by transition functions -/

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

theorem relation (z : vectors B hu ha) (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    transition a i j x * coeffs B hu ha z j x = coeffs B hu ha z i x := by
  let t : ↥(U i ⊓ U j) := ⟨x,hi,hj⟩
  have e := congrArg (B.object.value t)
    (z.property i j (U i ⊓ U j) le_top inf_le_left inf_le_right)
  rw [map_mul,glue_value,FlatLine.value_res,FlatLine.value_res] at e
  rw [coeffs_at B hu ha z j x hj,coeffs_at B hu ha z i x hi]
  exact e.symm

def make (h : Hol B U s)
    (e : ∀ i j x,x ∈ U i → x ∈ U j → transition a i j x * s j x = s i x) :
    vectors B hu ha := by
  let f (i : I) := B.ofGood (⊤ ⊓ U i) (s i) fun x hx => h i x hx.2
  refine ⟨f,?_⟩
  intro i j W hW hi hj
  apply Subtype.ext
  funext t
  have t₀ := glue_value B hu ha hi hj t
  rw [ComplexGeometry.Atlas.value (A:=B)] at t₀
  change s i t = ((Twist.glue B hu ha).g i j hi hj).val t * s j t
  rw [t₀,e i j t (hi t.property) (hj t.property)]

theorem make_coeffs (h : Hol B U s)
    (e : ∀ i j x,x ∈ U i → x ∈ U j → transition a i j x * s j x = s i x)
    (x : X) (hi : x ∈ U i) :
    coeffs B hu ha (make B hu ha h e) i x = s i x := by
  rw [coeffs_at B hu ha _ i x hi,ComplexGeometry.Atlas.value (A:=B)]
  rfl

end TwistSections
end
end ANNS.ChapterIV.JetTopology
