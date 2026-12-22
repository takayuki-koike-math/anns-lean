module

public import ANNS.ChapterIII.FiberLineBoundary
public import ANNS.ChapterIII.FiberScalarRestriction

/-! # ANNS III.2.206–209. Naturality of overlap representatives and actual cocycle coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2320000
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

variable (p : Represents P a)
include h r p

theorem writeOne_pull (q : Radial D) (d : D ≤ A)
    (hf : Overlap.Pairwise B P.U A F) :
    pull (Scalar.ab P.total (complex P)).obj (subpatch P d) 1 (writeOne P u h r p hf) =
      writeOne P u h q p (hf.restrict d) := by
  apply ext_one
  intro i j x
  refine (Scalar.pull_values P.total (complex P) (subpatch P d)
    (writeOne P u h r p hf) i j x).trans ?_
  exact (read_write_one P u h r p hf i j
    ⟨x.val,(subpatch P d).le i x.property.1,(subpatch P d).le j x.property.2⟩).trans
      (read_write_one P u h q p (hf.restrict d) i j x).symm

theorem local_cocycle {t : Cochain P A 1} (k : differential P A 1 t = 0) :
    Overlap.Cocycle B (adjust a u) A (localOne P u t) := by
  refine ⟨pairwise P u h r p t,?_⟩
  intro i j l x hi hj hl w hw
  let z := Line.insert P u i x w
  have hz : z ∈ domain P A := (p.insert_mem u h r hi).mpr hw
  have hi' : z ∈ patch P A i := ⟨hz,hi⟩
  have hj' : z ∈ patch P A j := ⟨hz,hj⟩
  have hl' : z ∈ patch P A l := ⟨hz,hl⟩
  have eq : readOne P t j l ⟨z,hj',hl'⟩ - readOne P t i l ⟨z,hi',hl'⟩ +
      readOne P t i j ⟨z,hi',hj'⟩ = 0 :=
    Scalar.triple P.total (complex P) k i j l z hi' hj' hl'
  rw [← localOne_apply P u,← localOne_apply P u,← localOne_apply P u] at eq
  change localOne P u t j l x (coord P u j z) - localOne P u t i l x (coord P u i z) +
    localOne P u t i j x (coord P u i z) = 0 at eq
  rwa [coord_switch P u h p (z := z) hi hj,coord_insert P u hi] at eq

end ANNS.ChapterIII.FiberExpansion.Line
