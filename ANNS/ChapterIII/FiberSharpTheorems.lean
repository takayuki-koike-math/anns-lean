module

public import ANNS.ChapterIII.FiberNonseparated

/-! # ANNS III.2.207–208. Simultaneous non-Hausdorff and infinite-dimensional examples in the natural topology. -/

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
open Sharp OrderedCech.TopologicalComparison Kazama
variable {ρ R S : ℝ}
variable (q : Critical (adjust a u) A ρ)

variable [CompactSpace X] [ConnectedSpace X] [Finite P.I]
variable (hn : ¬ IsOfFinAddOrder (line P)) (g : Good P.U)
include hn g p

theorem asymptotic (e : alpha P h = 0) :
    ∃ t : Critical (adjust a u) ⊤ 0,
      LimitOfBoundaries P (criticalCycle P u h Laurent.plane p t) ∧
      AllZero P u Laurent.plane p (t.hol B (adjust_closed p.closed u) Laurent.plane) ∧
      Nonseparated P (criticalClass P u h Laurent.plane p t) ∧
      ∀ D : Opens ℂ, Radial D →
        Nonseparated P (restrictOne P (le_top : D ≤ ⊤) (criticalClass P u h Laurent.plane p t)) := by
  obtain ⟨t,v,n,k⟩ := asymptotic_zero P u h p hn g e
  exact ⟨t,limit_boundary P u h Laurent.plane p t,v,
    critical_nonseparated P u h Laurent.plane p t n,
    fun D s => restricted_nonseparated P u h Laurent.plane p t s le_top (k D s)⟩

theorem intermediate (hp : 0 < alpha P h) (e : alpha P h < 1) (hr : 0 < R) :
    ∃ t : Critical (adjust a u) (disc false R) (alpha P h * R),
      LimitOfBoundaries P (criticalCycle P u h (Laurent.disk false hr) p t) ∧
      AllZero P u (Laurent.disk false hr) p
        (t.hol B (adjust_closed p.closed u) (Laurent.disk false hr)) ∧
      Nonseparated P (criticalClass P u h (Laurent.disk false hr) p t) ∧
      (∀ c : Bool, restrictOne P (subdisk c (le_refl R))
        (criticalClass P u h (Laurent.disk false hr) p t) ≠ 0) ∧
      (∀ c : Bool, ∀ S : ℝ, 0 < S → ∀ d : S ≤ R, restrictOne P (subdisk c d)
        (criticalClass P u h (Laurent.disk false hr) p t) = 0 ↔ S ≤ alpha P h * R) ∧
      ∀ c : Bool, ∀ S : ℝ, alpha P h * R < S → ∀ d : S ≤ R,
        Nonseparated P (restrictOne P (subdisk c d)
          (criticalClass P u h (Laurent.disk false hr) p t)) := by
  obtain ⟨t,v,n,k,l⟩ := intermediate_rate P u h p hn g hp e hr
  refine ⟨t,limit_boundary P u h (Laurent.disk false hr) p t,v,
    critical_nonseparated P u h (Laurent.disk false hr) p t n,k,l,?_⟩
  intro c S hs d
  have hs' := (mul_pos hp hr).trans hs
  exact restricted_nonseparated P u h (Laurent.disk false hr) p t (Laurent.disk c hs')
    (subdisk c d) fun z => hs.not_ge ((l c S hs' d).mp z)

end ANNS.ChapterIII.FiberExpansion.Line
