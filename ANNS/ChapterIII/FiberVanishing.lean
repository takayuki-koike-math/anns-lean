module

public import ANNS.ChapterIII.FiberLineCoefficient

/-! # ANNS III.2.206. Vanishing and restriction on all four fiber domains in right-derived cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2670000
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
variable [CompactSpace X] [ConnectedSpace X] (hn : ¬ IsOfFinAddOrder (line P))

include hn

theorem vanishes (f : Overlap.Cocycle B (adjust a u) A F) (q : Radial D)
    (k : Overlap.Inside A D (alpha P h)) (z : AllZero P u r p f) :
    firstClass P u h q p (f.restrict k.1) = 0 := by
  apply (first_zero P u h q p (f.restrict k.1)).mpr
  let d := Overlap.coordinates B
  have l := (allZero_iff P u r p f).mp z
  apply l.solve (cover P) (adjust_closed p.closed u) d.equiv d.larger
    (nontorsion P u p hn) f.hol r q
  rw [alpha_eq P u h p] at k
  exact k

theorem vanishes_iff (f : Overlap.Cocycle B (adjust a u) A F) (q : Radial D)
    (k : Overlap.Inside A D (alpha P h)) :
    restrictOne P k.1 (firstClass P u h r p f) = 0 ↔ AllZero P u r p f := by
  refine ⟨necessary_after P u h r p f q k.1,?_⟩
  intro z
  rw [first_restrict P u h r p f q k.1]
  exact vanishes P u h r p hn f q k z

theorem same_domain (f : Overlap.Cocycle B (adjust a u) A F)
    (k : Overlap.Inside A A (alpha P h)) :
    firstClass P u h r p f = 0 ↔ AllZero P u r p f :=
  ⟨necessary P u h r p f,vanishes P u h r p hn f r k⟩

theorem all_radial (f : Overlap.Cocycle B (adjust a u) A F) (k : alpha P h = 1) :
    firstClass P u h r p f = 0 ↔ AllZero P u r p f := by
  apply same_domain P u h r p hn f
  rw [k]
  exact Overlap.Inside.full r

open Kazama

theorem plane_vanishing (f : Overlap.Cocycle B (adjust a u) ⊤ F)
    (k : 0 < alpha P h) :
    firstClass P u h Laurent.plane p f = 0 ↔ AllZero P u Laurent.plane p f :=
  same_domain P u h Laurent.plane p hn f (Overlap.Inside.plane k)

theorem star_vanishing (f : Overlap.Cocycle B (adjust a u) starPlane F)
    (k : 0 < alpha P h) :
    firstClass P u h Laurent.punctured p f = 0 ↔ AllZero P u Laurent.punctured p f :=
  same_domain P u h Laurent.punctured p hn f (Overlap.Inside.punctured k)

theorem disc_vanishing (b : Bool) {R S : ℝ} (hr : 0 < R) (hs : 0 < S)
    (k : S ≤ alpha P h * R) (f : Overlap.Cocycle B (adjust a u) (disc b R) F) :
    restrictOne P (Overlap.Inside.disk b hr hs (alpha_bounds P h hn).2 k).1
      (firstClass P u h (Laurent.disk b hr) p f) = 0 ↔ AllZero P u (Laurent.disk b hr) p f :=
  vanishes_iff P u h (Laurent.disk b hr) p hn f (Laurent.disk b hs)
    (Overlap.Inside.disk b hr hs (alpha_bounds P h hn).2 k)

end ANNS.ChapterIII.FiberExpansion.Line
