module

public import ANNS.ChapterIII.FiberClassCriterion
public import ANNS.ChapterIII.FiberCriticalCocycle

/-! # ANNS III.2.207–208. Classes in derived cohomology, compatible with every radial restriction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2690000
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
open Sharp OrderedCech.TopologicalComparison Kazama
variable {ρ R S : ℝ}
variable (q : Critical (adjust a u) A ρ)

def criticalClass : HOne P A :=
  firstClass P u h r p (q.hol B (adjust_closed p.closed u) r)

omit [T2Space X] [SecondCountableTopology X] in
theorem critical_coeff : AllZero P u r p (q.hol B (adjust_closed p.closed u) r) :=
  (allZero_iff P u r p _).mpr (q.vanishing B r)

theorem critical_restrict (s : Radial D) (d : D ≤ A) :
    restrictOne P d (criticalClass P u h r p q) = criticalClass P u h s p (q.restrict d) :=
  first_restrict P u h r p (q.hol B (adjust_closed p.closed u) r) s d

theorem critical_represented : Represented P A (criticalClass P u h r p q) :=
  ⟨_,closed P u h r p (q.hol B (adjust_closed p.closed u) r),rfl⟩

theorem critical_zero (v : Represented P A (criticalClass P u h r p q)) :
    CoefficientZero P u h r p v := by
  intro n
  rw [coefficient_apply P u h r p v (q.hol B (adjust_closed p.closed u) r) rfl n]
  exact critical_coeff P u r p q n

variable [CompactSpace X] [ConnectedSpace X] (hn : ¬ IsOfFinAddOrder (line P))
include hn

theorem critical_ne (hw : w ∈ A) (e : ρ < ‖w‖) :
    criticalClass P u h r p q ≠ 0 :=
  fun z => q.obstruction (cover P) (adjust_closed p.closed u) (nontorsion P u p hn) r hw e
    ((first_zero P u h r p _).mp z)

theorem critical_nonzero (q : Critical (adjust a u) A 0) :
    criticalClass P u h r p q ≠ 0 :=
  fun z => q.nontrivial (cover P) (adjust_closed p.closed u) (nontorsion P u p hn) r
    ((first_zero P u h r p _).mp z)

theorem critical_shrink (s : Radial D) (k : Overlap.Inside A D (alpha P h)) :
    restrictOne P k.1 (criticalClass P u h r p q) = 0 :=
  (vanishes_iff P u h r p hn (q.hol B (adjust_closed p.closed u) r) s k).mpr
    (critical_coeff P u r p q)

end ANNS.ChapterIII.FiberExpansion.Line
