module

public import ANNS.ChapterIII.FiberLineFirst
public import ANNS.ChapterIII.FiberLineRate

/-! # ANNS III.2.206. Well-definedness of the coefficient classes on right-derived cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2490000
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

abbrev powerSheaf (n : ℤ) := Twist.power B (cover P) (adjust_closed p.closed u) n
abbrev target (n : ℤ) := Twist.HOne B (cover P) (adjust_closed p.closed u) n

omit [T2Space X] [SecondCountableTopology X] in
theorem power_picard (n : ℤ) :
    lineClass (powerSheaf P u p n) (Twist.invertible B (cover P)
      (closed_power (adjust_closed p.closed u) (-n))) = (-n) • line P := by
  refine (Twist.power_class B (cover P) (adjust_closed p.closed u) n).trans ?_
  rw [adjust_class (cover P) p.closed]
  exact congrArg (fun c => (-n) • c) p.picard

variable (f : Overlap.Cocycle B (adjust a u) A F)

abbrev coeffClass (n : ℤ) : target P u p n :=
  f.coefficientClass (cover P) (adjust_closed p.closed u) r n

def AllZero : Prop := ∀ n : ℤ, coeffClass P u r p f n = 0

omit [T2Space X] [SecondCountableTopology X] in
theorem allZero_iff : AllZero P u r p f ↔ Overlap.CoefficientsVanish B (adjust a u) A F :=
  f.vanish_iff (cover P) (adjust_closed p.closed u) r

theorem independent (g : Overlap.Cocycle B (adjust a u) A G)
    (e : firstClass P u h r p f = firstClass P u h r p g) (n : ℤ) :
    coeffClass P u r p f n = coeffClass P u r p g n :=
  f.independent (cover P) (adjust_closed p.closed u) g r ((first_eq P u h r p f g).mp e) n

omit [T2Space X] [SecondCountableTopology X] in
theorem coeff_restrict (q : Radial D) (d : D ≤ A) (n : ℤ) :
    coeffClass P u q p (f.restrict d) n = coeffClass P u r p f n :=
  f.natural (cover P) (adjust_closed p.closed u) r q d n

theorem necessary (e : firstClass P u h r p f = 0) : AllZero P u r p f :=
  (allZero_iff P u r p f).mpr (((first_zero P u h r p f).mp e).vanish r)

theorem necessary_after (q : Radial D) (d : D ≤ A)
    (e : restrictOne P d (firstClass P u h r p f) = 0) : AllZero P u r p f := by
  rw [first_restrict P u h r p f q d] at e
  intro n
  rw [← coeff_restrict P u r p f q d n]
  exact necessary P u h q p (f.restrict d) e n

end ANNS.ChapterIII.FiberExpansion.Line

