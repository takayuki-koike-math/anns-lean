module

public import ANNS.ChapterIII.FiberPeriodicBijection

/-! # ANNS III.2.209 (246). Fréchet model for the first cohomology, relative to a coordinate on the base. -/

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

def periodicIso (h : P.IsUnitaryFlat) (ord : addOrderOf (line P) = m) (k : Elliptic.CanonicalZero b) :
    let _ := oneTopology P A
    Space (powerImage A hm) ≃L[ℂ] HOne P A := by
  let _ := oneTopology P A
  exact liftIso P _ (functionCycle_continuous P u r l v hm t)
    _ (functionClass_apply P u r l v hm t) (functionClass_bijective P u h r l v hm t ord k)

theorem periodicIso_apply (ψ : Space (powerImage A hm)) :
    let _ := oneTopology P A
    periodicIso P u r l v hm t h ord k ψ = cup P l A (baseProjection P l v.generator)
      (t.pull hm r ψ) := rfl

theorem periodicIso_symm (x : HOne P A) (d : (m : ℤ) ∣ n) :
    let _ := oneTopology P A
    expand A (Kazama.extend (Kazama.values A (powerPull A hm
      ((periodicIso P u r l v hm t h ord k).symm x)))) n =
    v.basis (baseCoeff P u h r p l x (Overlap.untwisted_period (t.normalized p h) d)) := by
  let _ := oneTopology P A
  obtain ⟨ψ,rfl⟩ := (periodicIso P u r l v hm t h ord k).surjective x
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (functionClass_coordinate P u h r p l v hm t d ψ).symm

include h r l hm t k ord in
theorem periodic_hausdorff :
    let _ := oneTopology P A
    T2Space (HOne P A) := by
  let _ := oneTopology P A
  obtain ⟨w⟩ := base_basis P l k
  exact (periodicIso P u r l w hm t h ord k).symm.toHomeomorph.isEmbedding.t2Space

end ANNS.ChapterIII.FiberExpansion.Line
