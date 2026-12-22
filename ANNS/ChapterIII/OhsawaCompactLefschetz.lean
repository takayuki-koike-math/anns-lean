module

public import ANNS.ChapterIII.OhsawaOmegaWedge

/-! # ANNS III.2.196. The map from compactly supported (p,0)-classes is induced by wedge with ω. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2970000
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
variable [T2Space X] [SigmaCompactSpace X]

def omegaCycle (kg : g.Kahler) (p : ℕ) :
    cycles (dc ℒ b p) 0 →ₗ[ℂ] cycles ((ℒ).dbar ⊤ (p+1)) 1 where
  toFun v := by
    have hz : (ℒ).dbar ⊤ p 0 v.val.val = 0 :=
      congrArg Subtype.val (show dc ℒ b p 0 v.val = 0 from v.property)
    refine ⟨omegaWedge g p 0 v.val.val,?_⟩
    change (ℒ).dbar ⊤ (p+1) 1 (omegaWedge g p 0 v.val.val) = 0
    rw [omegaWedge_dbar g kg,hz,map_zero]
  map_add' u v := Subtype.ext (map_add (omegaWedge g p 0) u.val.val v.val.val)
  map_smul' c u := Subtype.ext (map_smul (omegaWedge g p 0) c u.val.val)

def compactLefschetz (kg : g.Kahler) (p : ℕ) : Dolc ℒ b p 0 →ₗ[ℂ] Dol ℒ (p+1) 1 :=
  (classOf ((ℒ).dbar ⊤ (p+1)) (fun _ v => (ℒ).dbar_square v) 1).comp
    ((omegaCycle g kg p).comp (zeroEquiv (dc ℒ b p) (dc_square ℒ b p)).toLinearMap)

theorem compactLefschetz_class (kg : g.Kahler) (v : cycles (dc ℒ b p) 0) :
    compactLefschetz g kg p (classOf (dc ℒ b p) (dc_square ℒ b p) 0 v) =
      classOf ((ℒ).dbar ⊤ (p+1)) (fun _ w => (ℒ).dbar_square w) 1
        (omegaCycle g kg p v) := rfl

theorem omegaCycle_asMixed (kg : g.Kahler) (v : cycles (dc ℒ b p) 0) :
    (ℒ).asMixed ⊤ (p+1) 1 (omegaCycle g kg p v).val =
      (omegaForm g ℒ ⊤).wedge ((ℒ).asMixed ⊤ p 0 v.val.val) :=
  omegaWedge_asMixed g v.val.val

theorem compactLefschetz_bijective (kg : g.Kahler) (p : ℕ)
    [Subsingleton (Dolc ℒ b p 0)] [Subsingleton (Dol ℒ (p+1) 1)] :
    Bijective (compactLefschetz g kg p) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

end ANNS.ChapterIII.Ohsawa
