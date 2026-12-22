module

public import ANNS.ChapterIII.GlobalStarExchange

/-! # ANNS III.2.106. Bidegrees of L and Λ including extinction on the lower faces -/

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

open NormalCoordinates

variable {v : P.MixedForm U}

theorem omega_type (a : P.Inside U) :
    (omegaForm g P U).val a ∈ degree a.val.domain 1 1 := by
  apply type_of_evaluate
  intro z hz
  rw [show Bidegree.evaluate _ z _ = _ from omega_val g a ⟨z,hz⟩]
  unfold ppForm
  apply Finset.sum_induction _ _ (fun _ _ ↦ type_add) type_zero
  intro i _
  apply Finset.sum_induction _ _ (fun _ _ ↦ type_add) type_zero
  intro j _
  apply type_smul
  unfold Bidegree.pair
  apply type_smul
  exact pure_mem _ _ _

theorem wedge_type (hv : P.ofDegree p q v.val) :
    P.ofDegree (p+1) (q+1) (wedgeE g P U v).val := by
  rw [wedge_eq]
  intro a ha i
  have he := wedge_degree (omega_type g ⟨a,ha⟩) (hv a ha i)
  rw [Nat.add_comm 1,Nat.add_comm 1] at he
  exact he

theorem unstar_type (hv : P.ofDegree p q v.val) :
    P.ofDegree (n-q) (n-p) (unstarE g P U v).val := by
  have he : unstarE g P U v = starE g P U (starE g P U (starE g P U v)) :=
    Subtype.ext (funext fun a ↦ unstar_sign (a.val.baseMetric g) (v.val a))
  rw [he,star_square g hv,map_smul]
  exact fun a ha i ↦ Submodule.smul_mem _ _ (star_type g hv a ha i)

theorem lower_type (hv : P.ofDegree p q v.val) :
    P.ofDegree (p-1) (q-1) (lowerE g P U v).val := by
  by_cases he : n < p ∨ n < q
  · rw [degree_vanish b hv he,map_zero]
    exact fun _ _ _ ↦ Submodule.zero_mem _
  have ht := unstar_type g (wedge_type g (star_type g hv))
  rw [show n - (n-p+1) = p-1 by omega,show n - (n-q+1) = q-1 by omega] at ht
  rw [lambda_eq,← wedge_eq]
  exact ht

theorem lower_zero (hv : P.ofDegree p q v.val) (he : p = 0 ∨ q = 0) :
    lowerE g P U v = 0 := by
  have ht := wedge_type g (star_type g hv)
  have h0 := degree_vanish b ht (by omega)
  rw [lambda_eq,← wedge_eq]
  change unstarE g P U (wedgeE g P U (starE g P U v)) = 0
  rw [h0,map_zero]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
