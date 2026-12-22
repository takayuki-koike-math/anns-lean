module

public import ANNS.ChapterIII.FiberEllipticCoefficients
public import ANNS.ChapterIII.FiberEllipticCurve

/-! # ANNS III.2.206–209. The degree zero class is the only obstruction on an elliptic curve in the non-torsion case. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2820000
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
variable [CompactSpace X] [ConnectedSpace X]
variable {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
open ANNS.NonnegativeCohomology
open Kazama
variable {R S : ℝ}
include k

variable (ht : ¬ IsOfFinAddOrder (line P))
include ht

theorem zero_degree (H : Overlap.Inside A A (alpha P h)) (x y : HOne P A) :
    x = y ↔ coeff P u h r p l x 0 = coeff P u h r p l y 0 := by
  rw [coeff_ext P u h r p l (rate_test P u h r p ht H)]
  refine ⟨fun f => f 0,fun f n => ?_⟩
  by_cases e : n = 0
  · rwa [e]
  exact (equation_241 P u p k ht e).elim _ _

theorem zero_degree_after (s : Radial D) (H : Overlap.Inside A D (alpha P h)) (x y : HOne P A) :
    restrictOne P H.1 x = restrictOne P H.1 y ↔
      coeff P u h r p l x 0 = coeff P u h r p l y 0 := by
  refine ⟨fun e => ?_,fun e => ?_⟩
  · rw [← coeff_natural P u h r p l s H.1 x,← coeff_natural P u h r p l s H.1 y,e]
  obtain ⟨F,f,rfl⟩ := formula P u h r p l x
  obtain ⟨G,g,rfl⟩ := formula P u h r p l y
  rw [coeff_formula,coeff_formula] at e
  have t : ∀ n, coeffClass P u r p f n = coeffClass P u r p g n := by
    intro n
    by_cases d : n = 0
    · rwa [d]
    exact (equation_241 P u p k ht d).elim _ _
  have w := (f.equivalent (cover P) (adjust_closed p.closed u) g r).mp t
  rw [first_restrict P u h r p f s,first_restrict P u h r p g s,first_eq]
  rw [alpha_eq P u h p] at H
  exact w.solve (cover P) (adjust_closed p.closed u) (Overlap.coordinates B).equiv
    (Overlap.coordinates B).larger (nontorsion P u p ht) (f.hol.difference g.hol) r s H

theorem degree_zero_obstruction (s : Radial D) (H : Overlap.Inside A D (alpha P h)) (x : HOne P A) :
    restrictOne P H.1 x = 0 ↔ coeff P u h r p l x 0 = 0 := by
  rw [coeff_criterion P u h r p ht l x s H]
  refine ⟨fun f => f 0,fun f n => ?_⟩
  by_cases e : n = 0
  · rwa [e]
  exact (equation_241 P u p k ht e).elim _ _

theorem disk_obstruction (j : Bool) (hr : 0 < R) (hs : 0 < S) (v : S ≤ alpha P h * R)
    (x : HOne P (disc j R)) :
    restrictOne P (Overlap.Inside.disk j hr hs (alpha_bounds P h ht).2 v).1 x = 0 ↔
      coeff P u h (Laurent.disk j hr) p l x 0 = 0 :=
  degree_zero_obstruction P u h (Laurent.disk j hr) p l k ht (Laurent.disk j hs)
    (Overlap.Inside.disk j hr hs (alpha_bounds P h ht).2 v) x

end ANNS.ChapterIII.FiberExpansion.Line

