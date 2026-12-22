import ANNS.ChapterIII.FlatFiberFunctions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
open CategoryTheory TopologicalSpace ANNS.ChapterIII
open ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Laurent
open ANNS.ChapterIII.FiberExpansion.Line
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry.AnalyticGeometry ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
variable [T2Space X] [SecondCountableTopology X] (h : P.IsUnitaryFlat)
variable [CompactSpace X] [ConnectedSpace X]
attribute [local instance] Line.zeroScalars

include h in
example (hc : ∀ i, IsPreconnected (P.U i : Set X)) : Line.Classification P :=
  Line.classification h hc

example : Line.HZero P A =
    ↥(Bump.H (SheafOfModules.unit (ComplexGeometry.structureSheaf P.total.object))
      (domain P A) 0) := rfl

example : Line.zeroTopology P A = TopologicalSpace.induced (Line.evaluate P A) inferInstance :=
  Line.zero_induced

include h in
example (hn : ¬ IsOfFinAddOrder (lineClass P.sheaf P.locally_free)) :
    let _ := Line.zeroTopology P Kazama.starPlane
    ∃ e : ℂ ≃L[ℂ] Line.HZero P Kazama.starPlane,
      ∀ c y, Line.evaluate P Kazama.starPlane (e c) y = c := by
  let _ := Line.zeroTopology P Kazama.starPlane
  exact ⟨infiniteIso h punctured hn,infiniteIso_apply h punctured hn⟩

include h in
example {m : ℕ} (hm : 0 < m) (e : addOrderOf (lineClass P.sheaf P.locally_free) = m)
    (t : Trivializes P u m) {r : ℝ} (hr : 0 < r) (b : Bool) :
    let _ := Line.zeroTopology P (Kazama.disc b r)
    ∃ d : Kazama.Space (powerImage (Kazama.disc b r) hm) ≃L[ℂ] Line.HZero P (Kazama.disc b r),
      ∀ g y, Line.evaluate P _ (d g) y = Kazama.values _ g (t.map hm (disk b hr) y) := by
  let _ := Line.zeroTopology P (Kazama.disc b r)
  exact ⟨finiteIso h hm e t (disk b hr),finiteIso_apply h hm e t (disk b hr)⟩

include h in
example {m : ℕ} (hm : 0 < m) (e : addOrderOf (Line.line P) = m)
    (hc : ∀ i, IsPreconnected (P.U i : Set X)) :
    ∃ v : P.I → Torus, ∀ z, P.total.Good (Line.power P v m) z := by
  obtain ⟨v,t⟩ := Line.trivialization h hc hm e
  exact ⟨v,t.good⟩
