module

public import ANNSUedaBridge.DirectTail

/-! # ANNS IV.3.7. Recovering each coefficient of a finite polynomial in a chosen window -/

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

def block (N : ℕ) : (∀ i : Fin (N+1), W i.val) →ₗ[ℂ] G :=
  ∑ i : Fin (N+1), (j i.val).comp (LinearMap.proj i)

theorem block_apply (N : ℕ) (x : ∀ i : Fin (N+1), W i.val) :
    block j N x = ∑ i, j i.val (x i) := by
  simp only [block, LinearMap.sum_apply, LinearMap.comp_apply,LinearMap.proj_apply]

include onDiag offDiag in
theorem read_block (N : ℕ) (x : ∀ i : Fin (N+1), W i.val) (i : Fin (N+1)) :
    d i.val (block j N x) = j i.val (x i) := by
  rw [block_apply,map_sum,Finset.sum_eq_single i]
  · exact onDiag i.val _
  · intro k _ h
    exact offDiag k.val i.val _ (fun e => h (Fin.ext e.symm))
  · exact fun h => (h (Finset.mem_univ i)).elim

include offDiag in
theorem outside (N : ℕ) (x : ∀ i : Fin (N+1), W i.val) {n : ℕ} (hn : N < n) :
    d n (block j N x) = 0 := by
  rw [block_apply,map_sum]
  exact Finset.sum_eq_zero fun i _ => offDiag i.val n _ (by omega)

end WeightSystem
end
end ANNS.ChapterIV.JetTopology
