module

public import ANNS.ChapterIII.FiberLinearModel

/-! # ANNS III.2.209. The one-dimensional family of constant fibers gives a topological isomorphism whenever pullback is onto. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2620000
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

def constantCycles (A : Opens ℂ) : ℂ →ₗ[ℂ] Cycles P A :=
  (cupLinear P A v.generator).comp (const P A)

include h r in
theorem constantCycles_continuous [Nonempty X] :
    let _ := cycleTopology P A
    Continuous (constantCycles P l v A) := by
  let _ := compactOpen P A
  let _ := cycleTopology P A
  exact (cup_continuous P v.generator A).comp (const_embedding h r).continuous

theorem constant_project (A : Opens ℂ) (c : ℂ) :
    pullBase P l A (v.basis.symm c) = project P A (constantCycles P l v A c) := by
  refine (cup_basis P l (const P A 1) v (v.basis.symm c)).trans ?_
  rw [v.basis.apply_symm_apply,← cup_apply,← map_smul,← map_smul,smul_eq_mul,mul_one]
  exact cup_apply P l _ _

variable [Countable P.I] [Nonempty X]

def pullIso (h : P.IsUnitaryFlat) (r : Radial A) (v : BaseBasis P l)
    (s : Surjective (pullBase P l A)) :
    let _ := oneTopology P A
    BaseOne B ≃L[ℂ] HOne P A := by
  let _ := oneTopology P A
  let f := (pullBase P l A).comp v.basis.symm.toLinearEquiv.toLinearMap
  have b : Bijective f := (show Bijective (pullBase P l A) from
    ⟨pull_injective P h r l,s⟩).comp v.basis.symm.bijective
  exact v.basis.trans (liftIso P (constantCycles P l v A) (constantCycles_continuous P h r l v)
    f (constant_project P l v A) b)

theorem pullIso_apply (s : Surjective (pullBase P l A)) (x : BaseOne B) :
    let _ := oneTopology P A
    pullIso P l h r v s x = pullBase P l A x := by
  let _ := oneTopology P A
  change pullBase P l A (v.basis.symm (v.basis x)) = _
  rw [v.basis.symm_apply_apply]

theorem pullIso_symm (s : Surjective (pullBase P l A)) (x : HOne P A) :
    let _ := oneTopology P A
    (pullIso P l h r v s).symm x = constantTerm P u h r p l x := by
  let _ := oneTopology P A
  obtain ⟨y,rfl⟩ := (pullIso P l h r v s).surjective x
  rw [ContinuousLinearEquiv.symm_apply_apply,pullIso_apply,term_pull]

end ANNS.ChapterIII.FiberExpansion.Line
