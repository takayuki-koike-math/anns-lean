module

public import ANNS.ChapterIII.OhsawaStrictVanish
public import ANNS.ChapterIII.HarmonicLefschetz
public import ANNS.ChapterIII.LefschetzBidegrees

/-! # ANNS III.2.196. Wedge with the Kähler form on smooth scalar Dolbeault forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3250000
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
open ClosedRange Dolbeault Atlas Atlas.Pure
open Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {φ : X → ℝ}
open ANNS.NonnegativeCohomology
local notation "ℒ" => ScalarForms.line A
variable (g : Fundamental.Metric b)

def omegaWedge (p q : ℕ) :
    (ℒ).Form ⊤ p q →ₗ[ℂ] (ℒ).Form ⊤ (p+1) (q+1) where
  toFun v := by
    let w := (ℒ).asMixed ⊤ p q v
    exact ⟨(wedgeE g ℒ ⊤ w).val,(wedgeE g ℒ ⊤ w).property,
      Hodge.wedge_type g (v := w) v.property.2⟩
  map_add' v w := by
    apply (ℒ).asMixed_injective ⊤ (p+1) (q+1)
    exact map_add ((wedgeE g ℒ ⊤).comp ((ℒ).asMixed ⊤ p q)) v w
  map_smul' c v := by
    apply (ℒ).asMixed_injective ⊤ (p+1) (q+1)
    exact map_smul ((wedgeE g ℒ ⊤).comp ((ℒ).asMixed ⊤ p q)) c v

theorem omegaWedge_asMixed (v : (ℒ).Form ⊤ p q) :
    (ℒ).asMixed ⊤ (p+1) (q+1) (omegaWedge g p q v) =
      (omegaForm g ℒ ⊤).wedge ((ℒ).asMixed ⊤ p q v) :=
  Hodge.wedge_eq g _

theorem omegaWedge_dbar (kg : g.Kahler) (v : (ℒ).Form ⊤ p q) :
    (ℒ).dbar ⊤ (p+1) (q+1) (omegaWedge g p q v) =
      omegaWedge g p (q+1) ((ℒ).dbar ⊤ p q v) := by
  apply (ℒ).asMixed_injective ⊤ (p+1) (q+2)
  exact Hodge.DeRham.wedge_anti g (flatLine b) kg ((ℒ).asMixed ⊤ p q v)

end ANNS.ChapterIII.Ohsawa

