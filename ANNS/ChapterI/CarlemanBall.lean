module

public import ANNS.ChapterI.CarlemanLocalization
public import ANNS.ChapterI.ManifoldUniqueContinuation

/-! # ANNS I.8.65 — the smooth ball principle in all dimensions for finite-dimensional systems

The target may have any norm. In particular complex-valued components are automatically treated as real pairs. This proof of weak unique continuation does not assume Aronszajn's theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

open UniqueContinuation

theorem ball_principle (n : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    BallPrinciple (Pi.basisFun ℝ (Fin n)) F := by
  intro a g x r K _ hk ha hg h z hz h₀
  let e := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let f := parts e g
  have hf : ∀ y ∈ ball x r,LocalBound f y := fun y hy ↦
    local_of_smooth_principal e (a := fun i j w ↦ a w i j) isOpen_ball hy ha hg hk h
  have h₁ : ZeroNear f z := by
    filter_upwards [h₀] with y hy i
    simp [f,parts,hy]
  intro y hy
  have he := (show ∀ᶠ w in 𝓝 y,∀ i,f i w = 0 from
    propagate isOpen_ball (convex_ball x r).isPreconnected hf hz h₁ y hy).self_of_nhds
  apply e.injective
  rw [Pi.zero_apply,map_zero]
  exact funext he

variable {M V : Type*} [TopologicalSpace M] [PreconnectedSpace M]
  [AddCommGroup V] [Module ℝ V]
  {B : M → Type*} [∀ y,AddCommGroup (B y)] [∀ y,Module ℝ (B y)]
  (s : V →ₗ[ℝ] (∀ y,B y)) (D : V →ₗ[ℝ] V)
  {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem manifold_unique (h : LocalSystem s D (Pi.basisFun ℝ (Fin n)) F)
    {u v : V} (hd : D u = D v) {x : M} (hx : ∀ᶠ y in 𝓝 x,s u y = s v y) : s u = s v :=
  uniqueness s D h (ball_principle n F) hd hx

end ANNS.Carleman
