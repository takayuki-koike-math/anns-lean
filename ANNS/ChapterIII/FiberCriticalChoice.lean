module

public import ANNS.ChapterIII.FiberCriticalClass

/-! # ANNS III.2.207–208. Choosing the weights from the intrinsic invariant of a given bundle. -/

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

variable [CompactSpace X] [Finite P.I]
variable (hn : ¬ IsOfFinAddOrder (line P)) (g : Good P.U)
include hn g p

theorem critical_degrees :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, 0 < k j) ∧
      Tendsto (Rate.root (Sharp.error (adjust a u)) ∘ k) atTop (𝓝 (alpha P h)) := by
  rw [alpha_eq P u h p]
  exact Sharp.subsequence (cover P) (adjust_closed p.closed u) (nontorsion P u p hn) B g

theorem critical_entire (e : alpha P h = 0) :
    Nonempty (Critical (adjust a u) ⊤ 0) := by
  obtain ⟨k,hk,hp,l⟩ := critical_degrees P u h p hn g
  rw [e] at l
  obtain ⟨c,t⟩ := entire_choice
    (errors (cover P) (adjust_closed p.closed u) (nontorsion P u p hn)) hk hp l
  exact ⟨⟨_,k,c,t⟩⟩

theorem critical_disk (hr : 0 < R) :
    Nonempty (Critical (adjust a u) (disc false R) (alpha P h * R)) := by
  obtain ⟨k,hk,hp,l⟩ := critical_degrees P u h p hn g
  obtain ⟨c,t⟩ := disc_choice (errors (cover P) (adjust_closed p.closed u)
    (nontorsion P u p hn)) hk hp l hr false
  exact ⟨⟨_,k,c,t⟩⟩

end ANNS.ChapterIII.FiberExpansion.Line
