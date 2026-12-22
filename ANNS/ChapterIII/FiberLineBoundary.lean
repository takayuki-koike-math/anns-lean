module

public import ANNS.ChapterIII.FiberLineLocal
public import ANNS.ChapterIII.FiberCoefficientClass

/-! # ANNS III.2.206–209. Equivalence of coboundaries for the ambient structure sheaf and the product equations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

def Reads (t : Cochain P A 1) (F : P.I → P.I → X → ℂ → ℂ) : Prop :=
  ∀ i j (z : ↥(patch P A i ⊓ patch P A j)),
    readOne P t i j z = F i j z.val.proj (coord P u i z)

include h r p

theorem boundary_iff (t : Cochain P A 1) (e : Reads P u t F) :
    (∃ v, differential P A 0 v = t) ↔ Overlap.Exact B (adjust a u) A F := by
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨_,family P u h r p v,?_⟩
    intro i j x hi hj w hw
    let y := Line.insert P u i x w
    let z : ↥(patch P A i ⊓ patch P A j) := ⟨y,insert_double P u h r p hi hj hw⟩
    have d := (readOne_delta P v i j z).symm.trans (e i j z)
    rw [← localZero_apply P u,← localZero_apply P u] at d
    change localZero P u v j x (coord P u j y) - localZero P u v i x (coord P u i y) =
      F i j x (coord P u i y) at d
    rwa [coord_switch P u h p (z := y) hi hj,coord_insert P u hi] at d
  rintro ⟨g,hg,k⟩
  refine ⟨writeZero P u h r p hg,ext_one P ?_⟩
  intro i j z
  rw [readOne_delta,read_write_zero,read_write_zero,e i j z,
    coord_switch P u h p z.property.1.2 z.property.2.2]
  exact k i j _ z.property.1.2 z.property.2.2 _ (coord_patch P u h r p z.property.1)

theorem write_boundary (k : Overlap.Pairwise B P.U A F) :
    (∃ v, differential P A 0 v = writeOne P u h r p k) ↔ Overlap.Exact B (adjust a u) A F :=
  boundary_iff P u h r p _ (read_write_one P u h r p k)

theorem write_difference (k : Overlap.Pairwise B P.U A F) (l : Overlap.Pairwise B P.U A G) :
    (∃ v, differential P A 0 v = writeOne P u h r p k - writeOne P u h r p l) ↔
      Overlap.Exact B (adjust a u) A (fun i j x w => F i j x w - G i j x w) := by
  refine boundary_iff P u h r p _ ?_
  intro i j z
  exact congrArg₂ (· - ·) (read_write_one P u h r p k i j z) (read_write_one P u h r p l i j z)

end ANNS.ChapterIII.FiberExpansion.Line

