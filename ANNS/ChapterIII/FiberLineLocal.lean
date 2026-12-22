module

public import ANNS.ChapterIII.FiberLineCochains

/-! # ANNS III.2.206–209. Restriction of either cochain degree to the product charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2240000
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
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}

def localZero (v : Cochain P A 0) (i : P.I) (x : X) (w : ℂ) :=
  Scalar.extend P.total (complex P) (Scalar.component P.total (complex P) v i)
    (Line.insert P u i x w)

def localOne (v : Cochain P A 1) (i j : P.I) (x : X) (w : ℂ) :=
  Scalar.extend P.total (complex P) (Scalar.double P.total (complex P) v i j)
    (Line.insert P u i x w)

theorem localZero_apply (v : Cochain P A 0) (i : P.I) (z : patch P A i) :
    localZero P u v i z.val.proj (coord P u i z) = readZero P v i z := by
  unfold localZero
  rw [insert_coord P u z.property.2]
  exact Scalar.extend_eq P.total (complex P) _ z

theorem localOne_apply (v : Cochain P A 1) (i j : P.I)
    (z : ↥(patch P A i ⊓ patch P A j)) :
    localOne P u v i j z.val.proj (coord P u i z) = readOne P v i j z := by
  unfold localOne
  rw [insert_coord P u z.property.1.2]
  exact Scalar.extend_eq P.total (complex P) _ z

variable (p : Represents P a)
include h r p

theorem family (v : Cochain P A 0) :
    Overlap.Family B P.U A (localZero P u v) := by
  intro i
  apply to_product P u (i := i) le_rfl
  intro x hx w hw
  exact Scalar.good P.total (complex P) _ (insert_patch P u h r p hx hw)

theorem pairwise (v : Cochain P A 1) :
    Overlap.Pairwise B P.U A (localOne P u v) := by
  intro i j
  apply to_product P u (i := i) inf_le_left
  intro x hx w hw
  exact Scalar.good P.total (complex P) _ (insert_double P u h r p hx.1 hx.2 hw)

theorem write_local (v : Cochain P A 1) :
    writeOne P u h r p (pairwise P u h r p v) = v := by
  apply ext_one
  intro i j z
  rw [read_write_one,localOne_apply]

end ANNS.ChapterIII.FiberExpansion.Line
