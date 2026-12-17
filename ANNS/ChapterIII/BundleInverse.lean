module

public import ANNS.ChapterIII.BundleOperator

/-! # ANNS III.2.11. The inverse of a holomorphic fiberwise isomorphism -/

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

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)
    {b : ∀ x, V x →ₗ[ℂ] W x}

variable (d : ∀ x, V x ≃ₗ[ℂ] W x)

def change (i : P.I) (j : Q.I) (hi : x ∈ P.U i) (hj : x ∈ Q.U j) :
    H r ≃L[ℂ] H s :=
  ((P.frameEquiv i x hi).symm.trans ((d x).trans (Q.frameEquiv j x hj))).toContinuousLinearEquiv

theorem operator_equiv (i : P.I) (j : Q.I) (hi : x ∈ P.U i) (hj : x ∈ Q.U j) :
    P.operator Q (fun z ↦ (d z).toLinearMap) i j x =
      (P.change Q d i j hi hj).toContinuousLinearMap := rfl

theorem inverse_operator (i : P.I) (j : Q.I) (hi : x ∈ P.U i) (hj : x ∈ Q.U j) :
    (P.operator Q (fun z ↦ (d z).toLinearMap) i j x).inverse =
      Q.operator P (fun z ↦ (d z).symm.toLinearMap) j i x :=
  ContinuousLinearMap.inverse_equiv (P.change Q d i j hi hj)

theorem inverse (h : P.IsMap Q (fun x ↦ (d x).toLinearMap)) :
    Q.IsMap P (fun x ↦ (d x).symm.toLinearMap) := by
  apply Q.of_operators
  intro x
  obtain ⟨i,hi⟩ := P.cover x
  obtain ⟨j,hj⟩ := Q.cover x
  have hu : x ∈ P.U i := hi
  have hv : x ∈ Q.U j := hj
  have he := P.operator_good Q (P.compatible Q h) hu hv
  have hin : AnalyticAt ℂ ContinuousLinearMap.inverse
      (P.operator Q (fun z ↦ (d z).toLinearMap) i j x) :=
    (contDiffAt_map_inverse (n := ω) (P.change Q d i j hu hv)).analyticAt
  refine ⟨j,i,hv,hu,(he.postcomp hin).congr ?_⟩
  filter_upwards [(P.U i).isOpen.eventually_mem hu,(Q.U j).isOpen.eventually_mem hv]
    with y hy hy'
  exact P.inverse_operator Q d i j hy hy'

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
