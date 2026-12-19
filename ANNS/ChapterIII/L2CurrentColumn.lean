module

public import ANNS.ChapterIII.L2CoordinateDistribution
public import ANNS.ChapterIII.DolbeaultIsomorphism

/-! # ANNS III.2.119. The distributional column of an L² form in any display -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open LocalDolbeault Positivity TensorProduct
variable (a : P.Inside ⊤)

theorem coordinate_embed (i : Slot a.val.dim r p q) (v : Tests P p q) :
    coordinateDistr g h a i (embed g h p q v) =
      smoothDistr a.val.domain (readCoeff i.2.1 i.2.2 (v.val.val a i.1)) := by
  rw [coordinateDistr_apply g h a i (represents_test g h v)]
  apply ContinuousLinearMap.ext
  intro φ
  rw [Represents.coeffDistribution_apply g h a (represents_test g h v) i,smoothDistr_apply]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ a.val.domain
  · let w : a.val.domain := ⟨z,hz⟩
    rw [show fieldCoeff g h a (fun x ↦ atFibre g h p q x v) i z =
      coord i (values v.val a w) from
        (fieldCoeff_in g h a _ i w).trans (coefficientAt_apply g h a i w v)]
    exact congrArg (· * φ z)
      (component_eval (v.val.val a i.1) ((exteriorBasis _).coord (code i.2.1 i.2.2)) z).symm
  simp [φ.zero_on_compl hz]

def l2Column (u : L2Forms g h p q) : DistributionColumn a.val.domain r :=
  fun i ↦ writeCoeffs (fun J : Index p a.val.dim ↦ fun K : Index q a.val.dim ↦
    coordinateDistr g h a (i,J,K) u)

theorem l2Column_type (u : L2Forms g h p q) (i : Fin r) :
    l2Column g h a u i ∈ forms (Current a.val.domain) a.val.dim p q :=
  write_mem _

theorem l2Column_embed (v : Tests P p q) (i : Fin r) :
    l2Column g h a (embed g h p q v) i = asCurrent a.val.domain (v.val.val a i) := by
  have he := congrArg (asCurrent a.val.domain) (formula_93 (test_degree v a.val a.property i))
  rw [← he]
  simp only [l2Column,writeCoeffs,coordinate_embed,asCurrent,map_sum,map_tmul,LinearMap.id_apply]

theorem l2Column_continuous (p q : ℕ) (i : Fin r)
    (η : Field (Test a.val.domain) a.val.dim) :
    Continuous fun u : L2Forms g h p q ↦ action a.val.domain (l2Column g h a u i) η := by
  simp only [l2Column,writeCoeffs,map_sum,LinearMap.sum_apply,action_pure]
  exact continuous_finsetSum _ fun J _ ↦ continuous_finsetSum _ fun K _ ↦
    coord_continuous g h a (i,J,K) _

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
