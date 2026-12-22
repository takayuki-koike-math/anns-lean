module

public import ANNS.ChapterIII.FiberCriticalChoice

/-! # ANNS III.2.207–208. The exact vanishing threshold on ordinary and punctured discs. -/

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

variable [CompactSpace X] [ConnectedSpace X] (hn : ¬ IsOfFinAddOrder (line P))
include hn

theorem persistent (q : Critical (adjust a u) ⊤ 0) (s : Radial D) :
    restrictOne P (le_top : D ≤ ⊤) (criticalClass P u h Laurent.plane p q) ≠ 0 := by
  rw [critical_restrict P u h Laurent.plane p q s le_top]
  exact critical_nonzero P u h s p hn (q.restrict le_top)

variable (hr : 0 < R) (b : Critical (adjust a u) (disc false R) (alpha P h * R))

theorem vanishes_below (hp : 0 < alpha P h) (s : Radial D) (d : D ≤ disc false R) :
    restrictOne P d (criticalClass P u h (Laurent.disk false hr) p b) = 0 ↔
      ∀ w ∈ D, ‖w‖ ≤ alpha P h * R := by
  constructor
  · intro e w hw
    rw [critical_restrict P u h (Laurent.disk false hr) p b s d] at e
    exact le_of_not_gt fun k => critical_ne P u h s p (b.restrict d) hn hw k e
  exact fun k => critical_shrink P u h (Laurent.disk false hr) p b hn s (inside_disk hp d k s)

theorem disk_threshold (hp : 0 < alpha P h) (c : Bool) (hs : 0 < S) (d : S ≤ R) :
    restrictOne P (subdisk c d) (criticalClass P u h (Laurent.disk false hr) p b) = 0 ↔
      S ≤ alpha P h * R := by
  rw [vanishes_below P u h p hn hr b hp (Laurent.disk c hs) (subdisk c d)]
  refine ⟨?_,fun k w hw => (mem_disc.mp hw).1.le.trans k⟩
  intro l
  by_contra! e
  obtain ⟨w,hw,v⟩ := outside_disk (b := c) (mul_nonneg hp.le hr.le) e
  exact v.not_ge (l w hw)

theorem fixed_disk_ne (e : alpha P h < 1) (c : Bool) :
    restrictOne P (subdisk c (le_refl R)) (criticalClass P u h (Laurent.disk false hr) p b) ≠ 0 := by
  have v := mul_lt_of_lt_one_left hr e
  obtain ⟨w,hw,j⟩ := outside_disk (b := c) (mul_nonneg (alpha_bounds P h hn).1 hr.le) v
  rw [critical_restrict P u h (Laurent.disk false hr) p b (Laurent.disk c hr) _]
  exact critical_ne P u h (Laurent.disk c hr) p (b.restrict _) hn hw j

end ANNS.ChapterIII.FiberExpansion.Line
