module

public import ANNS.ChapterIII.UnitaryPresentation
public import ANNS.ChapterIII.UedaChosenClass
public import ANNS.ChapterIII.FiberPowerEmbedding
public import ANNS.ChapterIII.FiberPowerFactor
public import ANNS.ChapterIII.FlatLineCriterionSections

/-! # ANNS III.2.205. Recovering the unitary cocycle of a presented line and its Picard order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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

abbrev Total {X : TopCat.{0}} (V : X → Type) := _root_.Bundle.TotalSpace (H 1) V

theorem cover : iSup P.U = ⊤ := P.frames.cover

abbrev line := lineClass P.sheaf P.locally_free

def Represents (a : Edges P.U Torus) : Prop :=
  Presents (R := B.object) (M := P.sheaf) (U := P.U) P.frames.line.frame (cover P) a

variable {P} {a : Edges P.U Torus}

theorem Represents.closed (p : Represents P a) : Closed a :=
  Presents.closed (R := B.object) (M := P.sheaf) p

theorem Represents.picard (p : Represents P a) :
    sheafI B.object (classOf (cover P) a p.closed) = line P :=
  presentation_picard (R := B.object) (M := P.sheaf)
    P.frames.line.frame (cover P) p P.locally_free

section
variable [T2Space X] [SecondCountableTopology X]

def flat (h : P.IsUnitaryFlat) : SpaceBundle.Flat.Structure B.object P.sheaf 1 :=
  ⟨one_pos,P.frames,P.unitary_iff.mp h⟩

theorem represents (h : P.IsUnitaryFlat) :
    ∃ a : Edges P.U Torus, Represents P a := structure_presents (flat h)

theorem Represents.entry (p : Represents P a) (h : P.IsUnitaryFlat)
    (i j : P.I) (x : X) (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    (P.transition i j x).val 0 0 = transition a i j x := by
  let y : P.overlap i j := ⟨x,hi,hj⟩
  have e := presentation_value (R := B.object) (M := P.sheaf)
    P.frames.line.frame (cover P) p i j y
  have d := FlatLine.line_coefficient (flat h) i j
  change UedaEstimate.Bundle.factor P.frames.line.frame i j =
    (P.frames.transition.matrix i j).val 0 0 at d
  rw [d] at e
  exact (congrArg (fun t : Matrix (Fin 1) (Fin 1) ℂ => t 0 0)
    (P.transition_value i j y)).symm.trans e

end

theorem Represents.order [T2Space X] [CompactSpace X] (p : Represents P a) :
    addOrderOf (classOf (cover P) a p.closed) = addOrderOf (line P) := by
  let := Serre.compact_countable B
  let : CompactSpace B.object.space := (inferInstance : CompactSpace X)
  have inj := sheaf_injective (example_2_31_i B.manifold)
  have e (m : ℕ) : m • classOf (cover P) a p.closed = 0 ↔ m • line P = 0 := by
    rw [← inj.eq_iff,map_nsmul,map_zero]
    exact iff_of_eq (congrArg (fun c => m • c = 0) p.picard)
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((e _).mpr (addOrderOf_nsmul_eq_zero _))
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((e _).mp (addOrderOf_nsmul_eq_zero _))

end ANNS.ChapterIII.FiberExpansion.Line

