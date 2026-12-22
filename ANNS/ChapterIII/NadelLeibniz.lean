module

public import ANNS.ChapterIII.NadelAllowed
public import ANNS.ChapterIII.HolomorphicDistributions

/-! # ANNS III.2.135. Leibniz rule for arbitrary smooth cutoffs on distributional forms -/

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

open DisplayProbe
open LocalDolbeault Positivity TensorProduct




open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


open WeightedIntegral
variable {G F : H d.dim → ℂ}


open Wirtinger
variable {Ω : Opens (H m)}

theorem test_product (a : Scalar Ω) (i : Fin m) (ψ : Test Ω) :
    partialOp (TestOp Ω) .anti i (scaleTest a ψ) =
      scaleTest (partialOp (direction Ω) .anti i a) ψ +
        scaleTest a (partialOp (TestOp Ω) .anti i ψ) := by
  apply TestFunction.ext
  intro z
  by_cases hz : z ∈ Ω
  · rw [Frame.test_anti]
    change _ = scaleTest _ _ z + scaleTest _ _ z
    rw [scaleTest_apply,scaleTest_apply,Frame.test_anti,partial_anti _ _ hz,
      show ⇑(scaleTest a ψ) = fun y => a.val y * ψ y from funext (scaleTest_apply _ _),
      Levi.Db_mul (scalar_diff a hz) (ψ.contDiff.differentiable (by simp) z)]
  rw [TestFunction.zero_on_compl _ hz,TestFunction.zero_on_compl _ hz]

theorem distribution_product (a : Scalar Ω) (i : Fin m) (T : Current Ω) :
    partialOp (currentDirection Ω) .anti i (scaleDistr a T) =
      scaleDistr (partialOp (direction Ω) .anti i a) T +
        scaleDistr a (partialOp (currentDirection Ω) .anti i T) := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [transposed]
  change -T (scaleTest a _) = T (scaleTest (partialOp (direction Ω) .anti i a) ψ)
    + (partialOp (currentDirection Ω) .anti i T) (scaleTest a ψ)
  rw [transposed,test_product,map_add]
  abel

def productTerm (a : Scalar Ω) : Module.End ℂ (Field (Current Ω) m) :=
  derive .anti (fun i => scaleDistr (partialOp (direction Ω) .anti i a))

theorem field_product (a : Scalar Ω) (T : Field (Current Ω) m) :
    onCurrents Ω .anti (currentField a T) =
      productTerm a T + currentField a (onCurrents Ω .anti T) := by
  induction T using TensorProduct.inductionOn with
  | tmul t v =>
    simp only [currentField,onCurrents,derivative,productTerm,TensorProduct.map_tmul,
      LinearMap.id_apply,derive_simple,map_sum,distribution_product,add_tmul,Finset.sum_add_distrib]
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,map_add,h,k]; abel


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
