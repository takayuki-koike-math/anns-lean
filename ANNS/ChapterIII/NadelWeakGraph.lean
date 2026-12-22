module

public import ANNS.ChapterIII.NadelPlateau

/-! # ANNS III.2.135. Maximal Dolbeault graphs give distributional equations even on incomplete manifolds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


open DisplayProbe.ChernPart
variable (d : P.Inside ⊤) (i : Fin 1) (η : Field (Test d.val.domain) d.val.dim)

def evalAction (p q : ℕ) : P.CurrentForm ⊤ p q →ₗ[ℂ] ℂ where
  toFun T := action d.val.domain (T.val d i) η
  map_add' T U := by
    change action d.val.domain (T.val d i + U.val d i) η = _
    rw [map_add,LinearMap.add_apply]
  map_smul' c T := by
    change action d.val.domain (c • T.val d i) η = _
    rw [map_smul,LinearMap.smul_apply]
    rfl

def actionCL (p q : ℕ) : L2Forms g h p q →L[ℂ] ℂ where
  toLinearMap := (evalAction d i η p q).comp (asDistribution g h p q)
  cont := distribution_continuous g h d p q i η

def derivativeCL (p q : ℕ) : L2Forms g h p q →L[ℂ] ℂ where
  toLinearMap := (evalAction d i η p (q+1)).comp
    ((P.currentDbar ⊤ p q).comp (asDistribution g h p q))
  cont := distribution_d_continuous g h d p q i η

/-- Localization replaces the global completeness assumption in
    `distribution_graph`. This is needed on small coordinate balls. -/
theorem graph_current {u : L2Forms g h p q} {y : L2Forms g h p (q+1)}
    (he : (u,y) ∈ (dolbeault g h p q).graph) :
    P.currentDbar ⊤ p q (asDistribution g h p q u) = asDistribution g h p (q+1) y := by
  apply CurrentForm.ext
  intro a ha i
  let d : P.Inside ⊤ := ⟨a,ha⟩
  apply action_ext
  intro ψ t
  let η := ψ ⊗ₜ[ℂ] t
  obtain ⟨c,hc⟩ := action_plateau g h d ψ t i p (q+1)
  have hl := (antiholomorphic g h p q).cutoff_D c
  refine hl.test_functional (embed_dense g h p q) (actionCL g h d i η p (q+1))
    (derivativeCL g h d i η p q) hc ?_ ((weak_iff g h u y).mp he)
  intro v
  change action a.domain ((P.currentDbar ⊤ p q
    (asDistribution g h p q (embed g h p q v))).val d i) η =
      action a.domain ((asDistribution g h p (q+1) (embed g h p (q+1)
        (testD P p q v))).val d i) η
  rw [asDistribution_test,asDistribution_test,embedForm_dbar,testAsForm_d]


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
