module

public import ANNS.ChapterIII.FiberEllipticProduct

/-! # ANNS III.2.209, concluding paragraph. Hausdorffness and finite dimension for all ordinary and punctured disc bundles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2710000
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
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars
variable (v : BaseBasis P l)
variable [CompactSpace X] [ConnectedSpace X] {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
variable (ht : ¬ IsOfFinAddOrder (line P))
variable (H : Overlap.Inside A A (alpha P h))

open OrderedCech.TopologicalComparison
variable [Finite P.I] (g : Good P.U) (j : Bool) {R : ℝ} (hr : 0 < R)

include l k g hr in
theorem disc_classification :
    let _ := oneTopology P (disc j R)
    (T2Space (HOne P (disc j R)) ↔ IsOfFinAddOrder (line P) ∨ alpha P h = 1) ∧
    (FiniteDimensional ℂ (HOne P (disc j R)) ↔
      ¬ IsOfFinAddOrder (line P) ∧ alpha P h = 1) ∧
    (FiniteDimensional ℂ (HOne P (disc j R)) →
      Module.finrank ℂ (HOne P (disc j R)) = 1) := by
  let _ := oneTopology P (disc j R)
  by_cases o : IsOfFinAddOrder (line P)
  · obtain ⟨s,f⟩ := torsion_dimension P h (Laurent.disk j hr) l k g o
    exact ⟨iff_of_true s (Or.inl o),iff_of_false f (fun p => p.1 o),fun p => (f p).elim⟩
  obtain ⟨s,f,d⟩ := disc_alternatives P h l k o g j hr
  simp only [o,false_or,not_false_eq_true,true_and]
  exact ⟨s,f,fun p => d (f.mp p)⟩

include h l k g hr in
theorem separated_infinite_iff_torsion :
    let _ := oneTopology P (disc j R)
    T2Space (HOne P (disc j R)) ∧ ¬ FiniteDimensional ℂ (HOne P (disc j R)) ↔
      IsOfFinAddOrder (line P) := by
  let _ := oneTopology P (disc j R)
  obtain ⟨a,f,_⟩ := disc_classification P h l k g j hr
  constructor
  · rintro ⟨s,n⟩
    by_contra ht
    exact n (f.mpr ⟨ht,(a.mp s).resolve_left ht⟩)
  exact fun o => ⟨a.mpr (Or.inl o),fun e => (f.mp e).1 o⟩

end ANNS.ChapterIII.FiberExpansion.Line

