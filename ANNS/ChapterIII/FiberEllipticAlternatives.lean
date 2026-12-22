module

public import ANNS.ChapterIII.FiberEllipticCorollary

/-! # ANNS III.2 after Proposition 209. Sharp Hausdorff and finite-dimensional criteria at every disc radius. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2710000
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
variable (v : BaseBasis P l)
variable [CompactSpace X] [ConnectedSpace X] {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
variable (ht : ¬ IsOfFinAddOrder (line P))
variable (H : Overlap.Inside A A (alpha P h))

open Sharp OrderedCech.TopologicalComparison
variable [Finite P.I] (q : Good P.U) (j : Bool) {R : ℝ} (hr : 0 < R)

include ht q hr in
theorem small_denominators (e : alpha P h < 1) :
    ∃ z : HOne P (disc j R), Nonseparated P z := by
  obtain ⟨a,d⟩ := represents h
  rcases (alpha_bounds P h ht).1.eq_or_lt with z|z
  · obtain ⟨_,_,_,_,s⟩ := asymptotic P 0 h d ht q z.symm
    exact ⟨_,s _ (Laurent.disk j hr)⟩
  obtain ⟨_,_,_,_,_,_,s⟩ := intermediate P 0 h d ht q z e hr
  exact ⟨_,s j R (mul_lt_of_lt_one_left hr e) le_rfl⟩

include ht q hr k l in
theorem disc_alternatives :
    let _ := oneTopology P (disc j R)
    (T2Space (HOne P (disc j R)) ↔ alpha P h = 1) ∧
    (FiniteDimensional ℂ (HOne P (disc j R)) ↔ alpha P h = 1) ∧
    (alpha P h = 1 → Module.finrank ℂ (HOne P (disc j R)) = 1) := by
  let _ := oneTopology P (disc j R)
  rcases (alpha_bounds P h ht).2.eq_or_lt with e|e
  · obtain ⟨z,f,d⟩ := regular_dimension P h (Laurent.disk j hr) l k ht e
    exact ⟨iff_of_true z e,iff_of_true f e,fun _ => d⟩
  obtain ⟨_,_,_,z,f⟩ := small_denominators P h ht q j hr e
  exact ⟨iff_of_false z e.ne,iff_of_false f e.ne,fun a => False.elim (e.ne a)⟩

end ANNS.ChapterIII.FiberExpansion.Line
