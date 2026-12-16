module

public import Oka.FibreInterpolation

/-! A finite generating system for the direct image bounds the number of points separated on any one fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Fibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {U V : Opens Y}
variable {I K : Type}


def combinations [Fintype K] (v : K → I → ℂ) : (K → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun a i := ∑ k, a k * v k i
  map_add' a b := by
    funext i
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    simp [mul_assoc,Finset.mul_sum]

theorem rank_bound [Fintype I] [Fintype K] (v : K → I → ℂ)
    (h : ∀ i : I, ∃ a : K → ℂ, ∀ j : I, ∑ k, a k * v k j = if j = i then 1 else 0) :
    Fintype.card I ≤ Fintype.card K := by
  choose a ha using h
  have hs : Function.Surjective (combinations v) := by
    intro u
    refine ⟨∑ i, u i • a i,?_⟩
    rw [map_sum]
    funext j
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change ∑ i, u i * (∑ k, a i k * v k j) = u j
    simp [ha]
  have e := LinearMap.finrank_le_finrank_of_surjective hs
  rwa [Module.finrank_pi,Module.finrank_pi] at e

theorem Separates.finite (g : Map A B f) (ht : (push g.ringMap A.unit).IsFiniteType)
    (h : Separates A f p) : (Fiber f p).Finite := by
  obtain ⟨V,hv,K,fk,u,hu⟩ := base_span g.ringMap ht p
  by_contra hn
  have hi : (Fiber f p).Infinite := hn
  obtain ⟨E,he,hnc⟩ := hi.exists_subset_card_eq (Fintype.card K + 1)
  let z : E → Fiber f p := fun i => ⟨i.val,he i.property⟩
  have hz : Function.Injective z := fun _ _ e => Subtype.ext (congrArg (fun x : Fiber f p => x.val) e)
  let v (k : K) (i : E) := A.ev (atFibre hv (z i)) (u k)
  suffices hcard : Fintype.card E ≤ Fintype.card K by
    rw [Fintype.card_coe,hnc] at hcard
    omega
  apply rank_bound v
  intro i
  obtain ⟨W,hw,s,hs⟩ := h.basis z hz i
  let l : V ⊓ W ≤ V := inf_le_left
  let r : V ⊓ W ≤ W := inf_le_right
  obtain ⟨T,k,ht',a,ha⟩ := hu _ l (ρ A.R (pre_le f r) s) p ⟨hv,hw⟩
  refine ⟨fun j => B.ev ⟨p,ht'⟩ (a j),?_⟩
  intro j
  have eq := congrArg (A.ev (atFibre ht' (z j))) ha
  rw [map_sum,A.res,A.res] at eq
  refine Eq.trans ?_ (eq.trans (hs j))
  apply Finset.sum_congr rfl
  intro w _
  rw [map_mul,g.ev,A.res]
  exact congrArg (fun x : T => B.ev x (a w) * v w j) (Subtype.ext (z j).property.symm)

end Oka.Grauert.Fibres
