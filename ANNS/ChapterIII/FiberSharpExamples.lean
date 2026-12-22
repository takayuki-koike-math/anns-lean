module

public import ANNS.ChapterIII.FiberSharpRestriction

/-! # ANNS III.2.207–208. One class simultaneously for all the domains in each assertion. -/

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

variable [CompactSpace X] [ConnectedSpace X] [Finite P.I]
variable (hn : ¬ IsOfFinAddOrder (line P)) (g : Good P.U)
include hn g p

theorem asymptotic_zero (e : alpha P h = 0) :
    ∃ q : Critical (adjust a u) ⊤ 0,
      AllZero P u Laurent.plane p (q.hol B (adjust_closed p.closed u) Laurent.plane) ∧
      criticalClass P u h Laurent.plane p q ≠ 0 ∧
      ∀ D : Opens ℂ, Radial D →
        restrictOne P (le_top : D ≤ ⊤) (criticalClass P u h Laurent.plane p q) ≠ 0 := by
  obtain ⟨q⟩ := critical_entire P u h p hn g e
  exact ⟨q,critical_coeff P u Laurent.plane p q,critical_nonzero P u h Laurent.plane p hn q,
    fun _ s => persistent P u h p hn q s⟩

theorem intermediate_rate (hp : 0 < alpha P h) (e : alpha P h < 1) (hr : 0 < R) :
    ∃ q : Critical (adjust a u) (disc false R) (alpha P h * R),
      AllZero P u (Laurent.disk false hr) p
        (q.hol B (adjust_closed p.closed u) (Laurent.disk false hr)) ∧
      criticalClass P u h (Laurent.disk false hr) p q ≠ 0 ∧
      (∀ c : Bool, restrictOne P (subdisk c (le_refl R))
        (criticalClass P u h (Laurent.disk false hr) p q) ≠ 0) ∧
      ∀ c : Bool, ∀ S : ℝ, 0 < S → ∀ d : S ≤ R, restrictOne P (subdisk c d)
        (criticalClass P u h (Laurent.disk false hr) p q) = 0 ↔ S ≤ alpha P h * R := by
  obtain ⟨q⟩ := critical_disk P u h p hn g hr
  obtain ⟨w,hw,v⟩ := outside_disk (b := false) (mul_nonneg hp.le hr.le) (mul_lt_of_lt_one_left hr e)
  exact ⟨q,critical_coeff P u (Laurent.disk false hr) p q,
    critical_ne P u h (Laurent.disk false hr) p q hn hw v,fixed_disk_ne P u h p hn hr q e,
    fun c _ hs => disk_threshold P u h p hn hr q hp c hs⟩

end ANNS.ChapterIII.FiberExpansion.Line
