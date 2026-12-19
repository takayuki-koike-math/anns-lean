module

public import ANNS.ChapterIII.HodgeAdjointExercise

/-! # ANNS III.2.105. The bidegree shifts of the two formal adjoints, including the boundary degrees -/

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

variable {v : P.MixedForm U}

theorem degree_vanish (b : A.Pure n) (hv : P.ofDegree p q v.val)
    (he : n < p ∨ n < q) : v = 0 := by
  apply Subtype.ext
  funext a i
  apply Bidegree.evaluate_ext
  intro z hz
  change Bidegree.evaluate a.val.domain z (v.val a i) = Bidegree.evaluate a.val.domain z 0
  rw [map_zero]
  have ht := evaluate_type (hv _ a.property i) hz
  refine type_induction (fun u ↦ u = 0) ?_ rfl
    (fun x y hx hy ↦ by rw [hx,hy,add_zero]) (fun c x hx ↦ by rw [hx,smul_zero]) ht
  intro J K
  have hj := Fintype.card_le_of_injective J J.injective
  have hk := Fintype.card_le_of_injective K K.injective
  simp only [Fintype.card_fin] at hj hk
  have hd : a.val.dim = n := dim_target a.val.admitted hz.1 b
  omega

theorem anti_type (hv : P.ofDegree p q v.val) :
    P.ofDegree p (q+1) (anti P U v).val :=
  fun a ha i ↦ anti_shift _ (hv a ha i)

theorem hol_type (hv : P.ofDegree p q v.val) :
    P.ofDegree (p+1) q (hol h U v).val :=
  fun a ha ↦ holOp_degree (h.gamma_type a) (hv a ha)

theorem antiDag_type (hv : P.ofDegree p q v.val) :
    P.ofDegree p (q-1) (antiDag g h U v).val := by
  by_cases he : n < p ∨ n < q
  · rw [degree_vanish b hv he,map_zero]
    exact fun _ _ _ ↦ Submodule.zero_mem _
  have ht := star_type g (hol_type h (star_type g hv))
  rw [show n - (n-p) = p by omega,show n - (n-q+1) = q-1 by omega] at ht
  exact ht

theorem holDag_type (hv : P.ofDegree p q v.val) :
    P.ofDegree (p-1) q (holDag g P U v).val := by
  by_cases he : n < p ∨ n < q
  · rw [degree_vanish b hv he,map_zero]
    exact fun _ _ _ ↦ Submodule.zero_mem _
  have ht := star_type g (anti_type (star_type g hv))
  rw [show n - (n-p+1) = p-1 by omega,show n - (n-q) = q by omega] at ht
  exact ht

theorem antiDag_zero (hv : P.ofDegree p 0 v.val) : antiDag g h U v = 0 := by
  have ht := hol_type h (star_type g hv)
  have he := degree_vanish b ht (Or.inl (by omega))
  rw [antiDag,LinearMap.comp_apply,LinearMap.comp_apply,he,map_zero]

theorem holDag_zero (hv : P.ofDegree 0 q v.val) : holDag g P U v = 0 := by
  have ht := anti_type (star_type g hv)
  have he := degree_vanish b ht (Or.inr (by omega))
  rw [holDag,LinearMap.comp_apply,LinearMap.comp_apply,he,map_zero]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
