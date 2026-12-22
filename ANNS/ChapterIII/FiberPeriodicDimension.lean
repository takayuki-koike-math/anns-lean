module

public import ANNS.ChapterIII.FiberPeriodicRestriction
public import ANNS.ChapterIII.FiberInfiniteFunctions
public import ANNS.ChapterIII.FiberGoodDistance
public import ANNS.ChapterIII.FiberHZero

/-! # ANNS III.2.209. The torsion alternative for all radial domains, using a single common trivialization. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2840000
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
variable (hm : 0 < m) (t : Trivializes P u m) {n : ℤ}
variable [CompactSpace X] [ConnectedSpace X]
variable (ord : addOrderOf (line P) = m) {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
open scoped TensorProduct
variable [Countable P.I] (q : Radial D) (d : D ≤ A)

omit [Countable P.I] in
include h r l hm t ord k in
theorem periodic_infinite : ¬ FiniteDimensional ℂ (HOne P A) := by
  intro f
  obtain ⟨w⟩ := base_basis P l k
  exact power_infinite r hm
    (FiniteDimensional.of_injective _ (functionClass_injective P u h r l w hm t ord))

include h r l hm t ord k in
theorem periodic_dimension :
    let _ := oneTopology P A
    T2Space (HOne P A) ∧ ¬ FiniteDimensional ℂ (HOne P A) :=
  ⟨periodic_hausdorff P u h r l hm t ord k,periodic_infinite P u h r l hm t ord k⟩

open OrderedCech.TopologicalComparison
variable (g : Good P.U)

include h r l k g in
theorem torsion_dimension (o : IsOfFinAddOrder (line P)) :
    let _ := oneTopology P A
    T2Space (HOne P A) ∧ ¬ FiniteDimensional ℂ (HOne P A) := by
  let _ := oneTopology P A
  have H := addOrderOf_pos_iff.mpr o
  obtain ⟨v,t⟩ := trivialization h (Sharp.connected_patch g) H rfl
  exact periodic_dimension P v h r l H t rfl k

end ANNS.ChapterIII.FiberExpansion.Line
