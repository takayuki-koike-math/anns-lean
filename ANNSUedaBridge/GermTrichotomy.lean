module

public import ANNSUedaBridge.TensorLimit
public import ANNSUedaBridge.NonTorsionLimit

/-! # ANNS IV.1.44. All three arithmetic alternatives for the locally convex limit of disc cohomology. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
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

variable [Finite P.I] (g : Good P.U)

include h l k g in
theorem torsion (o : IsOfFinAddOrder (line P)) :
    T2Space (Germ P) ∧ ¬ FiniteDimensional ℂ (Germ P) := by
  have H := addOrderOf_pos_iff.mpr o
  obtain ⟨v,t⟩ := trivialization h (Sharp.connected_patch g) H rfl
  let e := seriesIso P v l (base_basis P l k).some H t h rfl k
  let _ := PowerGerm.separated H
  exact ⟨e.toHomeomorph.t2Space,fun _ =>
    PowerGerm.infinite H e.symm.toLinearEquiv.finiteDimensional⟩

include h l k g in
/-- No choice of torsion trivialization or cocycle representative in the statement. -/
theorem example_1_44 :
    (T2Space (Germ P) ↔ IsOfFinAddOrder (line P) ∨
      (¬ IsOfFinAddOrder (line P) ∧ 0 < alpha P h)) ∧
    (FiniteDimensional ℂ (Germ P) ↔ ¬ IsOfFinAddOrder (line P) ∧ 0 < alpha P h) ∧
    (FiniteDimensional ℂ (Germ P) → Module.finrank ℂ (Germ P) = 1) := by
  by_cases o : IsOfFinAddOrder (line P)
  · obtain ⟨s,f⟩ := torsion P h l k g o
    exact ⟨iff_of_true s (Or.inl o),iff_of_false f (fun q => q.1 o),fun x => (f x).elim⟩
  obtain ⟨s,f,_⟩ := non_torsion P h l k o g
  simp only [o,false_or,not_false_eq_true,true_and]
  exact ⟨s,f,fun x => (positive_case P h l k o (f.mp x)).2.2.1⟩

include h l k g in
theorem infinite_separated :
    T2Space (Germ P) ∧ ¬ FiniteDimensional ℂ (Germ P) ↔ IsOfFinAddOrder (line P) := by
  obtain ⟨s,f,_⟩ := example_1_44 P h l k g
  rw [s,f]
  tauto

end LinearTube
end
end ANNS.ChapterIV.JetTopology
