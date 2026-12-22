module

public import ANNSUedaBridge.RadialSystem
public import ANNS.ChapterIII.FiberSharpTheorems

/-! # ANNS IV.1.44. The explicit persistent germ from (245) is nonzero in the closure of zero. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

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

/-- A separated model is not imposed on the limit. A persistent class in
the closure of zero on a single stage prevents separation. -/
theorem persistent {i : ℕ} (x : HOne P (stageDisc i))
    (k : ∀ j,∀ l : i ≤ j,restrictOne P (nested l) x ≠ 0)
    (b : let _ := oneTopology P (stageDisc i); x ∈ closure ({0} : Set (HOne P (stageDisc i)))) :
    germ P i x ≠ 0 ∧ germ P i x ∈ closure ({0} : Set (Germ P)) := by
  let _ := oneTopology P (stageDisc i)
  refine ⟨fun hx => ?_,MapsTo.closure (f:=germ P i) (s:=({0} : Set (HOne P (stageDisc i))))
    (fun _ he => (congrArg (germ P i) (mem_singleton_iff.mp he)).trans (map_zero _))
    (continuous P i) b⟩
  obtain ⟨j,l,e⟩ := (vanishes P i x).mp hx
  exact k j l e

open Sharp OrderedCech.TopologicalComparison
variable [CompactSpace X] [ConnectedSpace X] [Finite P.I]
    (hn : ¬ IsOfFinAddOrder (line P)) (g : Good P.U)

include hn g in
theorem critical (e : alpha P h = 0) :
    ∃ z : Germ P,z ≠ 0 ∧ z ∈ closure ({0} : Set (Germ P)) := by
  obtain ⟨a,t⟩ := represents h
  obtain ⟨q,_,_,_,f⟩ := asymptotic P 0 h t hn g e
  let x := criticalClass P 0 h Laurent.plane t q
  refine ⟨_,persistent P (i:=0) (restrictOne P (le_top : stageDisc 0 ≤ ⊤) x)
    ?_ (f _ (radial 0)).2.1⟩
  intro j l
  rw [trans]
  exact (f _ (radial j)).1

include hn g in
theorem not_t2 (e : alpha P h = 0) : ¬ T2Space (Germ P) := by
  intro ht
  obtain ⟨z,hz,k⟩ := critical P h hn g e
  rw [isClosed_singleton.closure_eq] at k
  exact hz k

end LinearTube
end
end ANNS.ChapterIV.JetTopology
