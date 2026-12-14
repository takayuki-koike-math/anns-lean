module

public import ANNS.ChapterI.SphereSuspension

/-! # The zero-sphere and the complex unit circle in real coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.Spheres

open ANNS.AlgebraicTopology CategoryTheory.Limits Metric


def circleCoordinates : Circle ≃ₜ Round 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (p := fun z ↦ z ∈ sphere (0:ℂ) 1)
    (q := fun z ↦ z ∈ sphere (0 : Eucl 2) 1)
    (fun x ↦ by simp)

theorem oneDim_norm (x : Eucl 1) : ‖x‖ = ‖x 0‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

theorem finite_zero_sphere : Finite (Round 0) := by
  have h : (sphere (0:ℝ) 1).Finite := by rw [Real.sphere_eq_pair _ zero_le_one]; simp
  let f : Round 0 → ↥(sphere (0:ℝ) 1) := fun x ↦ ⟨x.val 0,by
    rw [mem_sphere_zero_iff_norm, ← oneDim_norm]
    exact mem_sphere_zero_iff_norm.mp x.property⟩
  let : Finite ↥(sphere (0:ℝ) 1) := h
  exact Finite.of_injective f (by
    intro x y he
    apply Subtype.ext
    ext i
    fin_cases i
    exact congrArg Subtype.val he)

theorem zero_sphere_vanishing (q : ℕ) (hq : q ≠ 0) : IsZero (H 0 q) := by
  let : Finite (Round 0) := finite_zero_sphere
  let : DiscreteTopology (Round 0) := inferInstance
  exact _root_.AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) q Z (TopCat.of (Round 0)) hq

end ANNS.Spheres
