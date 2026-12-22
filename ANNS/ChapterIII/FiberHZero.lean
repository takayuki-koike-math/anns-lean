module

public import ANNS.ChapterIII.FiberLineDerived

/-! # ANNS III.2.205. Holomorphic functions on all four fibre domains of a unitary flat line -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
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
variable {m : ℕ}
variable {P u} (t : Trivializes P u m) (hm : 0 < m)
open Topology

attribute [local instance] zeroScalars

variable [CompactSpace X]

include h in
theorem trivialization (hc : ∀ i, IsPreconnected (P.U i : Set X)) (hm : 0 < m)
    (e : addOrderOf (line P) = m) : ∃ u : P.I → Torus, Trivializes P u m := by
  obtain ⟨a,p⟩ := represents h
  obtain ⟨u,q⟩ := preconnected_normalize (cover P) hc p.closed hm
    ((p.order.trans e) ▸ addOrderOf_nsmul_eq_zero _)
  exact ⟨u,p.trivializes h q⟩

/-- The same trivialization and the same holomorphic power function work
    simultaneously on all the fibre domains. -/
def Classification (P : HolBundle.Presentation B V 1) : Prop :=
  (¬ IsOfFinAddOrder (line P) → ∀ A : Opens ℂ, Radial A →
    let _ := zeroTopology P A
    ∃ e : ℂ ≃L[ℂ] HZero P A, ∀ c y, evaluate P A (e c) y = c) ∧
  (∀ (m : ℕ) (hm : 0 < m), addOrderOf (line P) = m →
    ∃ u : P.I → Torus, ∃ t : Trivializes P u m,
      (∀ z, P.total.Good (power P u m) z) ∧
      ∀ (A : Opens ℂ) (r : Radial A),
        let _ := zeroTopology P A
        ∃ e : Kazama.Space (powerImage A hm) ≃L[ℂ] HZero P A,
          ∀ g y, evaluate P A (e g) y = Kazama.values _ g (t.map hm r y))

variable [ConnectedSpace X]

include h in
theorem classification (hc : ∀ i, IsPreconnected (P.U i : Set X)) : Classification P := by
  constructor
  · intro hn D d
    let _ := zeroTopology P D
    exact ⟨infiniteIso h d hn,infiniteIso_apply h d hn⟩
  intro k hk e
  obtain ⟨v,t⟩ := trivialization h hc hk e
  refine ⟨v,t,t.good,?_⟩
  intro D d
  let _ := zeroTopology P D
  exact ⟨finiteIso h hk e t d,finiteIso_apply h hk e t d⟩

end ANNS.ChapterIII.FiberExpansion.Line
