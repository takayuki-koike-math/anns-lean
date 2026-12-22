module

public import ANNSUedaBridge.RadialLF
public import ANNSUedaBridge.IntermediateLimit
public import ANNSUedaBridge.RadialCritical

/-! # ANNS IV.1.44. All non-torsion cases, including infinite dimensionality in the asymptotically zero case. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 604000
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

include l hn g in
theorem critical_case (he : alpha P h = 0) :
    (∃ z : Germ P,z ≠ 0 ∧ z ∈ closure ({0} : Set (Germ P))) ∧
      ¬ T2Space (Germ P) ∧ ¬ FiniteDimensional ℂ (Germ P) :=
  ⟨critical P h hn g he,not_t2 P h hn g he,
    fun _ => not_t2 P h hn g he (finite_separated P h l)⟩

include l hn g k in
theorem non_torsion :
    (T2Space (Germ P) ↔ 0 < alpha P h) ∧
      (FiniteDimensional ℂ (Germ P) ↔ 0 < alpha P h) ∧
      (0 < alpha P h → Nonempty (Germ P ≃L[ℂ] ℂ)) := by
  rcases (alpha_bounds P h hn).1.eq_or_lt with e|e
  · obtain ⟨_,a,c⟩ := critical_case P h l hn g e.symm
    exact ⟨iff_of_false a e.not_lt,iff_of_false c e.not_lt,fun hp => (e.not_lt hp).elim⟩
  obtain ⟨s,f,_,d⟩ := positive_case P h l k hn e
  exact ⟨iff_of_true s e,iff_of_true f e,fun _ => d⟩

end LinearTube
end
end ANNS.ChapterIV.JetTopology
