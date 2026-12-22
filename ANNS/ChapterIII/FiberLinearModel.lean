module

public import ANNS.ChapterIII.FiberCupContinuous
public import ANNS.ChapterIII.FiberFrechetQuotient

/-! # ANNS III.2.209. Linear realizations by a family of Čech cocycles carry the specified quotient topology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2580000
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
variable [Countable P.I] {E : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [CompleteSpace E] [FirstCountableTopology E] [PolynormableSpace ℂ E]
variable (v : E →ₗ[ℂ] Cycles P A)
variable (c : let _ := cycleTopology P A; Continuous v)
variable (f : E →ₗ[ℂ] HOne P A) (d : ∀ x, f x = project P A (v x))

include c d

theorem lift_quotient (s : Surjective f) :
    let _ := oneTopology P A
    Topology.IsQuotientMap f := by
  let _ := cycleTopology P A
  let _ := oneTopology P A
  change Topology.IsQuotientMap (⇑f)
  have e : ⇑f = project P A ∘ v := funext d
  rw [e]
  have r : Surjective (project P A ∘ v) := e ▸ s
  exact UnionOne.realize (X := Scalar.smooth P.total (complex P)) (Scalar.unitSheaf P.total)
    (patch_cover P A) v c r

def liftIso (b : Bijective f) :
    let _ := oneTopology P A
    E ≃L[ℂ] HOne P A := by
  let _ := oneTopology P A
  let e := LinearEquiv.ofBijective f b
  have q := lift_quotient P v c f d b.2
  refine ⟨e,q.continuous,q.continuous_iff.mpr ?_⟩
  exact continuous_id.congr fun x => (e.symm_apply_apply x).symm

theorem liftIso_apply (b : Bijective f) (x : E) :
    let _ := oneTopology P A
    liftIso P v c f d b x = f x := rfl

end ANNS.ChapterIII.FiberExpansion.Line
