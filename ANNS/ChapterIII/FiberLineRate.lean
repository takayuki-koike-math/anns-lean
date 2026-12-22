module

public import ANNS.ChapterIII.FiberLineClass
public import ANNS.ChapterIII.FiberModuliRate

/-! # ANNS III.2.206–208. The intrinsic number α of a non-torsion unitary line bundle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2340000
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
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)

def character : Class X Torus :=
  classOf (cover P) (represents h).choose (represents h).choose_spec.closed

theorem picard_character : sheafI B.object (character (X := X) (B := B) P h) = line P :=
  (represents h).choose_spec.picard

variable [CompactSpace X]

theorem character_eq : character P h = classOf (cover P) (adjust a u) (adjust_closed p.closed u) := by
  let : CompactSpace B.object.space := (inferInstance : CompactSpace X)
  rw [adjust_class (cover P) p.closed]
  exact (sheaf_injective (example_2_31_i B.manifold)) ((picard_character P h).trans p.picard.symm)

omit [SecondCountableTopology X] in
theorem nontorsion (hn : ¬ IsOfFinAddOrder (line P)) :
    ¬ IsOfFinAddOrder (classOf (cover P) (adjust a u) (adjust_closed p.closed u)) := by
  rw [← addOrderOf_eq_zero_iff,adjust_class (cover P) p.closed,p.order]
  exact addOrderOf_eq_zero_iff.mpr hn

def alpha := Overlap.approximation B (character P h)

theorem alpha_eq : alpha P h = Overlap.approximation B
    (classOf (cover P) (adjust a u) (adjust_closed p.closed u)) :=
  congrArg (Overlap.approximation B) (character_eq P u h p)

theorem alpha_bounds (hn : ¬ IsOfFinAddOrder (line P)) :
    0 ≤ alpha P h ∧ alpha P h ≤ 1 := by
  obtain ⟨a,t⟩ := represents h
  rw [alpha_eq P 0 h t]
  exact Overlap.approximation_bound B (nontorsion P 0 t hn)

theorem alpha_picard {V' : X → Type} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℂ (V' x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V')]
    (Q : HolBundle.Presentation B V' 1) (k : Q.IsUnitaryFlat) (e : line P = line Q) :
    alpha P h = alpha Q k := by
  let : CompactSpace B.object.space := (inferInstance : CompactSpace X)
  apply congrArg (Overlap.approximation B)
  exact (sheaf_injective (example_2_31_i B.manifold))
    ((picard_character P h).trans (e.trans (picard_character Q k).symm))

end ANNS.ChapterIII.FiberExpansion.Line

