module

public import ANNS.ChapterIII.FiberLinePatches

/-! # ANNS III.2.206–209. From holomorphic families and overlap functions to actual cochains -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2520000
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

abbrev Cochain (A : Opens ℂ) (q : ℕ) := Scalar.cochains P.total (complex P) (patch P A) q
abbrev differential (A : Opens ℂ) (q : ℕ) :=
  Scalar.differential P.total (complex P) (patch P A) q

abbrev readZero (v : Cochain P A 0) (i : P.I) :=
  Scalar.value P.total (complex P) (Scalar.component P.total (complex P) v i)

abbrev readOne (v : Cochain P A 1) (i j : P.I) :=
  Scalar.value P.total (complex P) (Scalar.double P.total (complex P) v i j)

theorem ext_one {v w : Cochain P A 1} (e : ∀ i j x, readOne P v i j x = readOne P w i j x) :
    v = w := Scalar.ext_one P.total (complex P) e

theorem readOne_delta (v : Cochain P A 0) (i j : P.I) (x : ↥(patch P A i ⊓ patch P A j)) :
    readOne P (differential P A 0 v) i j x =
      readZero P v j ⟨x.val,x.property.2⟩ - readZero P v i ⟨x.val,x.property.1⟩ :=
  Scalar.delta_values P.total (complex P) v i j x

variable (p : Represents P a)

def writeZero (hs : Overlap.Family B P.U A s) : Cochain P A 0 :=
  Scalar.vertices P.total (complex P) (U := patch P A)
    (fun i => Scalar.make P.total (complex P) (patch P A i) (fun z => s i z.proj (coord P u i z))
      (fun _ hz => evaluate_patch P u h r p (hs i) hz hz.2))

def writeOne (hf : Overlap.Pairwise B P.U A F) : Cochain P A 1 :=
  Scalar.edges P.total (complex P) (U := patch P A)
    (fun i j => Scalar.make P.total (complex P) (patch P A i ⊓ patch P A j)
      (fun z => F i j z.proj (coord P u i z))
      (fun _ hz => evaluate_patch P u h r p (hf i j) hz.1 ⟨hz.1.2,hz.2.2⟩))

theorem read_write_zero (hs : Overlap.Family B P.U A s) (i : P.I) (z : patch P A i) :
    readZero P (writeZero P u h r p hs) i z = s i z.val.proj (coord P u i z) := by
  unfold readZero writeZero
  rw [Scalar.vertices_apply]
  rfl

theorem read_write_one (hf : Overlap.Pairwise B P.U A F) (i j : P.I)
    (z : ↥(patch P A i ⊓ patch P A j)) :
    readOne P (writeOne P u h r p hf) i j z = F i j z.val.proj (coord P u i z) := by
  unfold readOne writeOne
  rw [Scalar.edges_apply]
  rfl

theorem closed (k : Overlap.Cocycle B (adjust a u) A F) :
    differential P A 1 (writeOne P u h r p k.hol) = 0 := by
  apply Scalar.closed P.total (complex P)
  intro i j l z hi hj hl
  change readOne P _ j l ⟨z,hj,hl⟩ - readOne P _ i l ⟨z,hi,hl⟩ + readOne P _ i j ⟨z,hi,hj⟩ = 0
  rw [read_write_one,read_write_one,read_write_one,coord_switch P u h p hi.2 hj.2]
  exact k.eqn i j l z.proj hi.2 hj.2 hl.2 _ (coord_patch P u h r p hi)

end ANNS.ChapterIII.FiberExpansion.Line
