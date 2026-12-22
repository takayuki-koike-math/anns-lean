module

public import ANNS.ChapterIII.FiberTensorRestriction
public import ANNS.ChapterIII.FiberPeriodicIso

/-! # ANNS III.2.209 (246). The isomorphism on the algebraic tensor product with its finite-factor topology. -/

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

abbrev tensorTopology (B : ComplexGeometry.Atlas X) (W : Opens ℂ) :=
  TensorOne.topology (BaseOne B) (Space W)

def equation_246 (h : P.IsUnitaryFlat) (ord : addOrderOf (line P) = m)
    (k : Elliptic.CanonicalZero b) :
    let _ := tensorTopology B (powerImage A hm)
    let _ := oneTopology P A
    (BaseOne B ⊗[ℂ] Space (powerImage A hm)) ≃L[ℂ] HOne P A := by
  let _ := tensorTopology B (powerImage A hm)
  let _ := oneTopology P A
  let w := (base_basis P l k).some
  exact (TensorOne.coordinate w.basis _).trans (periodicIso P u r l w hm t h ord k)

theorem equation_246_pure (x₀ : BaseOne B) (ψ : Space (powerImage A hm)) :
    let _ := tensorTopology B (powerImage A hm)
    let _ := oneTopology P A
    equation_246 P u r l hm t h ord k (x₀ ⊗ₜ[ℂ] ψ) = cup P l A x₀ (t.pull hm r ψ) := by
  let _ := tensorTopology B (powerImage A hm)
  let _ := oneTopology P A
  let w := (base_basis P l k).some
  change periodicIso P u r l w hm t h ord k
    (TensorOne.coordinate w.basis _ (x₀ ⊗ₜ[ℂ] ψ)) = _
  rw [TensorOne.coordinate_pure,map_smul,functionClass_cup P u r l w hm t]
  rfl

theorem equation_246_coordinate (x : BaseOne B ⊗[ℂ] Space (powerImage A hm)) :
    let _ := tensorTopology B (powerImage A hm)
    let _ := oneTopology P A
    equation_246 P u r l hm t h ord k x =
      periodicIso P u r l v hm t h ord k (TensorOne.coordinate v.basis _ x) := by
  let _ := tensorTopology B (powerImage A hm)
  let _ := oneTopology P A
  obtain ⟨ψ,rfl⟩ := TensorOne.decompose v.basis x
  rw [equation_246_pure,TensorOne.coordinate_pure,map_smul,
    functionClass_cup P u r l v hm t]
  rfl

omit [Countable P.I] in
include l k in
theorem tensor_tvs (W : Opens ℂ) :
    let _ := tensorTopology B W
    IsTopologicalAddGroup (BaseOne B ⊗[ℂ] Space W) ∧
      ContinuousSMul ℂ (BaseOne B ⊗[ℂ] Space W) :=
  TensorOne.tvs (base_basis P l k).some.basis

end ANNS.ChapterIII.FiberExpansion.Line

