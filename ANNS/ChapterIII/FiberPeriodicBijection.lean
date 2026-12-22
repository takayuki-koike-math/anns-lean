module

public import ANNS.ChapterIII.FiberCoordinateDescent
public import ANNS.ChapterIII.FiberPeriodicInjection
public import ANNS.ChapterIII.FiberBaseCriterion

/-! # ANNS III.2.209 (246). Surjectivity by Laurent descent with no reduction in radius. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2930000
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

variable [Countable P.I]

include h ord k in
theorem functionClass_surjective : Surjective (functionClass P u r l v hm t) := by
  obtain ⟨a,p⟩ := represents h
  intro x
  obtain ⟨F,f,rfl⟩ := formula P u h r p l x
  obtain ⟨ψ,H⟩ := Overlap.coordinate_function (baseSpace (B := B)) r f
    (t.normalized p h) v.coord v.coord_continuous (cover P) hm
  refine ⟨ψ,(periodic_coord_eq P u h r p l k v hm ord t _ _).mpr ?_⟩
  intro n d
  rw [functionClass_coordinate P u h r p l v hm t d,H,
    Overlap.selected_on _ _ _ _ d,baseCoeff_formula]
  rfl

include h ord k in
theorem functionClass_bijective : Bijective (functionClass P u r l v hm t) :=
  ⟨functionClass_injective P u h r l v hm t ord,
    functionClass_surjective P u h r l v hm t ord k⟩

end ANNS.ChapterIII.FiberExpansion.Line
