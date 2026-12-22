module

public import ANNSUedaBridge.PolynomialBlock

/-! # ANNS IV.3.7. Computing the quotient by all modes above a fixed degree -/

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

variable {S : Type} [AddCommGroup S] [Module ℂ S]
variable {N : ℕ} (t : G →ₗ[ℂ] S)
  (kernel : ∀ y : G, t y = 0 ↔ ∀ n, n ≤ N → d n y = 0)
  (lift : ∀ y n, ∃ w : W n, d n y = j n w)


include onDiag offDiag kernel in
theorem same (x : ∀ i : Fin (N+1), W i.val) (y : G) :
    t (block j N x) = t y ↔ ∀ i : Fin (N+1), j i.val (x i) = d i.val y := by
  rw [← sub_eq_zero,← map_sub,kernel]
  constructor
  · intro h i
    have e := h i.val (Nat.le_of_lt_succ i.isLt)
    rwa [map_sub,read_block j d onDiag offDiag,sub_eq_zero] at e
  · intro h n hn
    let i : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
    rw [map_sub,sub_eq_zero]
    exact (read_block j d onDiag offDiag N x i).trans (h i)

include onDiag offDiag hinj kernel lift in
theorem quotient (onto : Surjective t) : Bijective (t.comp (block j N)) := by
  constructor
  · intro x y h
    funext i
    apply hinj i.val
    exact ((same j d onDiag offDiag t kernel x _).mp h i).trans
      (read_block j d onDiag offDiag N y i)
  · intro z
    obtain ⟨y,rfl⟩ := onto z
    exact ⟨fun i => (lift y i.val).choose,
      (same j d onDiag offDiag t kernel _ _).mpr fun i => (lift y i.val).choose_spec.symm⟩

end WeightSystem
end
end ANNS.ChapterIV.JetTopology
