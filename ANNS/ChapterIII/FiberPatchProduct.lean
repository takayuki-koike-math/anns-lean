module

public import ANNS.ChapterIII.FiberLinePatches
public import ANNS.ChapterIII.KazamaOpenStein

/-! # ANNS III.2.205–209. The homeomorphism on each framed open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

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
open Kazama.Suspension ANNS.ChapterIII.Coherence
variable (h : P.IsUnitaryFlat) (r : Radial A) (p : Represents P a)

def basePoint (A : Opens ℂ) (i : P.I) (y : patch P A i) : P.U i := ⟨y.val.proj,y.property.2⟩

def fiberPoint (A : Opens ℂ) (i : P.I) (y : patch P A i) : ℂ := coord P u i y.val

theorem basePoint_continuous (A : Opens ℂ) (i : P.I) : Continuous (basePoint P A i) := by
  have c : Continuous (fun z : Total V => z.proj) :=
    continuous_iff_continuousAt.mpr fun z => (P.projection z).1
  exact (c.comp continuous_subtypeVal).subtype_mk _

theorem fiberPoint_continuous (A : Opens ℂ) (i : P.I) :
    Continuous (fiberPoint P u A i) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (coord_good P u z.property.2).continuousAt.comp continuous_subtypeVal.continuousAt

theorem frame_continuous (i : P.I) :
    Continuous (fun z : P.U i × ℂ => Line.insert P u i z.1.val z.2) := by
  let e := fun z : P.U i × ℂ => (z.1.val,fun _ : Fin 1 => z.2)
  have c : Continuous e := (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_pi fun _ => continuous_snd)
  exact continuous_iff_continuousAt.mpr fun z =>
    (parametrization_regular P u (i := i) (y := e z) z.1.property).1.comp (f := e) c.continuousAt

variable [T2Space X] [SecondCountableTopology X]

def patchEquiv (i : P.I) : ↥(patch P A i) ≃ₜ (↥(P.U i) × ↥A) where
  toFun y := (basePoint P A i y,⟨fiberPoint P u A i y,coord_patch P u h r p y.property⟩)
  invFun y := ⟨Line.insert P u i y.1.val y.2.val,insert_patch P u h r p y.1.property y.2.property⟩
  left_inv y := Subtype.ext (insert_coord P u y.property.2)
  right_inv y := Prod.ext rfl (Subtype.ext (coord_insert P u y.1.property y.2.val))
  continuous_toFun := (basePoint_continuous P A i).prodMk
    ((fiberPoint_continuous P u A i).subtype_mk _)
  continuous_invFun := ((frame_continuous P u i).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

end ANNS.ChapterIII.FiberExpansion.Line
