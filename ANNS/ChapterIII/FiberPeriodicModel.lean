module

public import ANNS.ChapterIII.FiberPullSplitting
public import ANNS.ChapterIII.FiberCupContinuous
public import ANNS.ChapterIII.FiberLinearModel

/-! # ANNS III.2.209 (246). Multiplying a generator of the base cohomology by functions of the global power coordinate. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2590000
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

def functionCycle : Space (powerImage A hm) →ₗ[ℂ] Cycles P A :=
  (cupLinear P A v.generator).comp (t.pull hm r)

def functionClass : Space (powerImage A hm) →ₗ[ℂ] HOne P A :=
  (cup P l A (baseProjection P l v.generator)).comp (t.pull hm r)

theorem functionCycle_continuous :
    let _ := cycleTopology P A
    Continuous (functionCycle P u r l v hm t) := by
  let _ := compactOpen P A
  let _ := cycleTopology P A
  exact (cup_continuous P v.generator A).comp (t.pull_continuous hm r)

theorem functionClass_apply (ψ : Space (powerImage A hm)) :
    functionClass P u r l v hm t ψ = project P A (functionCycle P u r l v hm t ψ) :=
  cup_apply P l v.generator (t.pull hm r ψ)

theorem functionClass_cup (x₀ : BaseOne B) (ψ : Space (powerImage A hm)) :
    cup P l A x₀ (t.pull hm r ψ) = v.basis x₀ • functionClass P u r l v hm t ψ := by
  rw [functionClass_apply]
  exact cup_basis P l _ v x₀

theorem functionClass_coordinate (d : (m : ℤ) ∣ n) (ψ : Space (powerImage A hm)) :
    v.basis (baseCoeff P u h r p l (functionClass P u r l v hm t ψ)
      (Overlap.untwisted_period (t.normalized p h) d)) =
    expand A (Kazama.extend (Kazama.values A (powerPull A hm ψ))) n := by
  rw [functionClass,LinearMap.comp_apply,periodic_coefficient P u h r p l _ hm t d,map_smul,
    show v.basis (baseProjection P l v.generator) = 1 from v.unit,smul_eq_mul,mul_one]

end ANNS.ChapterIII.FiberExpansion.Line

