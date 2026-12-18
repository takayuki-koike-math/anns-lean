module

public import Oka.ExceptionalFibre
public import Oka.FibreJumpExample

/-! The global finiteness criterion on a section with vertical projective lines. Every analytic set can occur, including an infinite closed discrete set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreJump
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable (b : Atlas B) (T : Set Y)

theorem exceptional_eq (hT : AnalyticSubset B T) :
    Exceptional.bad (π Y) (sheaf b T) = T := by
  unfold Exceptional.bad
  rw [support b T hT]
  ext p
  change (carrier T ∩ Fiber (π Y) p).Infinite ↔ _
  refine ⟨fun h => Classical.byContradiction fun hp => h ?_,infinite T p⟩
  rw [singleton T p hp]
  exact finite_singleton _

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (hT : AnalyticSubset B T)

include H hT

theorem finite_first :
    Leray.FiniteOn (atlas b).scalars (carrier T) 1 ↔ T.Finite := by
  let u := liftReduced (projection b)
  have eq : (pull u.σ ⊤).comp b.scalars = (atlas b).scalars :=
    (projection b).scalars (atlas b) b
  rw [← eq,← support b T hT]
  have h : T.Finite ↔ (Exceptional.bad (π Y) (sheaf b T)).Finite := by rw [exceptional_eq b T hT]
  rw [h]
  exact ⟨Leray.finite_first (atlas b) b (projection b) H u b.scalars rfl
    (proper b T) (coherent b T hT),
    fun h => Leray.finite_positive (atlas b) b (projection b) H u b.scalars rfl
      (proper b T) h 1 Nat.one_pos⟩

theorem finite_all :
    (∀ q, 0 < q → Leray.FiniteOn (atlas b).scalars (carrier T) q) ↔ T.Finite := by
  refine ⟨fun h => (finite_first b T H hT).mp (h 1 Nat.one_pos),?_⟩
  let u := liftReduced (projection b)
  have eq : (pull u.σ ⊤).comp b.scalars = (atlas b).scalars :=
    (projection b).scalars (atlas b) b
  rw [← eq,← support b T hT]
  have h : T.Finite ↔ (Exceptional.bad (π Y) (sheaf b T)).Finite := by rw [exceptional_eq b T hT]
  rw [h]
  exact Leray.finite_positive (atlas b) b (projection b) H u b.scalars rfl (proper b T)

theorem levels (ht : T.Finite) :
    ∃ r : ℕ, ∀ n ≥ r, ∃ m : ℕ, ∀ k ≥ m, ∀ j : ℕ, 0 < j →
      Exceptional.Computes (liftReduced (projection b)) j b.scalars (atlas b) b
        (sheaf b T) T k n := by
  have hs : (Exceptional.bad (π Y) (sheaf b T)).Finite := by rw [exceptional_eq b T hT]; exact ht
  have h := Exceptional.two_orders (liftReduced (projection b)) b.scalars (atlas b) b H
    (proper b T) (coherent b T hT) rfl hs
  rwa [exceptional_eq b T hT] at h
end Oka.Grauert.FibreJump
