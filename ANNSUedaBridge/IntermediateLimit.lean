module

public import ANNSUedaBridge.PositiveLimit

/-! # ANNS IV.1.44. Every disc is nonseparated and infinite-dimensional but the limit is a line. -/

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

open OrderedCech.TopologicalComparison
variable [CompactSpace X] [ConnectedSpace X] {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
    (hn : ¬ IsOfFinAddOrder (line P)) (hp : 0 < alpha P h)

include l k hn hp in
theorem positive_case [Countable P.I] :
    T2Space (Germ P) ∧ FiniteDimensional ℂ (Germ P) ∧ Module.finrank ℂ (Germ P) = 1 ∧
      Nonempty (Germ P ≃L[ℂ] ℂ) := by
  obtain ⟨a,t⟩ := represents h
  let e := (formula_280 P 0 h t l k hn hp).symm.trans (base_basis P l k).some.basis
  exact ⟨e.symm.toHomeomorph.t2Space,e.symm.toLinearEquiv.finiteDimensional,
    e.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ),⟨e⟩⟩

variable [Finite P.I] (g : Good P.U)

include l k hn hp g in
theorem intermediate_case (he : alpha P h < 1) :
    (∀ R : ℝ,0 < R →
      let _ := oneTopology P (disc false R)
      ¬ T2Space (HOne P (disc false R)) ∧ ¬ FiniteDimensional ℂ (HOne P (disc false R))) ∧
    T2Space (Germ P) ∧ Module.finrank ℂ (Germ P) = 1 := by
  have t := positive_case P h l k hn hp
  refine ⟨?_,t.1,t.2.2.1⟩
  intro R hR
  let _ := oneTopology P (disc false R)
  obtain ⟨s,f,_⟩ := disc_alternatives P h l k hn g false hR
  exact ⟨fun c => he.ne (s.mp c),fun c => he.ne (f.mp c)⟩

end LinearTube
end
end ANNS.ChapterIV.JetTopology
