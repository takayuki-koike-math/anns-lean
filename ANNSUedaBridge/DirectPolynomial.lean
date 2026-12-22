module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # ANNS IV.3.7. Algebra of finite polynomial representatives -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open scoped DirectSum Classical

namespace WeightSystem

variable {G : Type} [AddCommGroup G] [Module ℂ G]
variable {W : ℕ → Type} [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
  (j : ∀ n, W n →ₗ[ℂ] G) (d : ℕ → G →+ G)
  (onDiag : ∀ n (x : W n), d n (j n x) = j n x)
  (offDiag : ∀ n m (x : W n), m ≠ n → d m (j n x) = 0)
  (hinj : ∀ n, Injective (j n))

def realize : (⨁ n, W n) →ₗ[ℂ] G := DirectSum.toModule ℂ ℕ G j

theorem realize_single (n : ℕ) (x : W n) :
    realize j (DirectSum.lof ℂ ℕ W n x) = j n x :=
  by rw [realize,DirectSum.toModule_lof]

include onDiag offDiag in
theorem read (n : ℕ) (x : ⨁ k, W k) : d n (realize j x) = j n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero,DirectSum.zero_apply,map_zero]
  | of i x =>
    rw [← DirectSum.lof_eq_of ℂ,realize_single,DirectSum.lof_eq_of]
    by_cases h : n = i
    · subst i
      rw [DirectSum.of_eq_same,onDiag]
    rw [DirectSum.of_eq_of_ne _ _ _ h,offDiag i n x h,map_zero]
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,DirectSum.add_apply,map_add]

include onDiag offDiag hinj in
theorem independent : Injective (realize j) := by
  intro x y e
  apply DirectSum.ext_component ℂ
  intro n
  apply hinj n
  exact ((read j d onDiag offDiag n x).symm.trans (congrArg (d n) e)).trans
    (read j d onDiag offDiag n y)

end WeightSystem
end
end ANNS.ChapterIV.JetTopology
