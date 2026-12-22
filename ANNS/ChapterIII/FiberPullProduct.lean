module

public import ANNS.ChapterIII.FiberBaseCriterion

/-! # ANNS III.2.209. Pullback of a scalar cocycle and multiplication by a section on the total domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2540000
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
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars
variable (y y' : BaseCycles P) (g g' : Sections P A) (c : ℂ)

abbrev entry (y : BaseCycles P) := Scalar.entry B (baseSpace (B := B)) y

def cupCochain : Cochain P A 1 :=
  Scalar.edges P.total (complex P) (U := patch P A)
    (fun i j => Scalar.make P.total (complex P) (patch P A i ⊓ patch P A j)
      (fun z => entry P y i j z.proj * Scalar.extend P.total (complex P) g z)
      (fun z hz => ((Scalar.entry_good B _ y hz.1.2 hz.2.2).comp (P.projection z)).smul
        (Scalar.good P.total (complex P) g hz.1.1)))

theorem read_cup (i j : P.I) (x : ↥(patch P A i ⊓ patch P A j)) :
    readOne P (cupCochain P y g) i j x =
      entry P y i j x.val.proj * values P A g ⟨x.val,x.property.1.1⟩ := by
  unfold readOne cupCochain
  rw [Scalar.edges_apply]
  exact congrArg (fun t => entry P y i j x.val.proj * t)
    (Scalar.extend_eq P.total (complex P) g ⟨x.val,x.property.1.1⟩)

theorem cup_closed : differential P A 1 (cupCochain P y g) = 0 := by
  apply Scalar.closed P.total (complex P)
  intro i j k z hi hj hk
  change readOne P _ j k ⟨z,hj,hk⟩ - readOne P _ i k ⟨z,hi,hk⟩ + readOne P _ i j ⟨z,hi,hj⟩ = 0
  rw [read_cup,read_cup,read_cup,← sub_mul,← add_mul]
  exact (congrArg (fun t => t * values P A g ⟨z,hi.1⟩)
    (Scalar.entry_triple B _ y hi.2 hj.2 hk.2)).trans (zero_mul _)

def cupCycle : Cycles P A :=
  Scalar.cycle P.total (complex P) _ (cup_closed P y g)

theorem cup_entry (hi : z ∈ patch P A i) (hj : z ∈ patch P A j) :
    Scalar.entry P.total (complex P) (cupCycle P y g) i j z =
      entry P y i j z.proj * values P A g ⟨z,hi.1⟩ :=
  (Scalar.entry_eq P.total (complex P) _ hi hj).trans (read_cup P y g i j ⟨z,hi,hj⟩)

theorem cup_add_left : cupCycle P (y + y') g = cupCycle P y g + cupCycle P y' g := by
  apply Scalar.ext_cycle
  intro i j z hi hj
  rw [cup_entry P _ g hi hj,Scalar.entry_add _ _ _ _ hi hj,cup_entry P _ g hi hj,
    cup_entry P _ g hi hj]
  unfold entry
  rw [Scalar.entry_add B _ _ _ hi.2 hj.2,add_mul]

theorem cup_smul_left : cupCycle P (c • y) g = c • cupCycle P y g := by
  apply Scalar.ext_cycle
  intro i j z hi hj
  rw [cup_entry P _ g hi hj,Scalar.entry_smul _ _ _ _ hi hj,cup_entry P _ g hi hj]
  unfold entry
  rw [Scalar.entry_smul B _ _ _ hi.2 hj.2,mul_assoc]

end ANNS.ChapterIII.FiberExpansion.Line
