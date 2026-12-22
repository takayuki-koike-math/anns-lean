module

public import ANNSUedaBridge.DirectPolynomial

/-! # ANNS IV.3.7. A finite-dimensional polynomial subspace forces eventual vanishing -/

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
  (j : ∀ n, W n →ₗ[ℂ] G)

theorem bounded_support [FiniteDimensional ℂ (⨁ n, W n)] :
    ∀ᶠ n in atTop, Subsingleton (W n) := by
  let b := Module.finBasis ℂ (⨁ n, W n)
  let S := Finset.univ.biUnion fun i => (b i).support
  filter_upwards [eventually_gt_atTop (S.sup id)] with n h
  have m : n ∉ S := fun e => h.not_ge (Finset.le_sup (f := id) e)
  have zero : DirectSum.component ℂ ℕ W n = 0 := by
    apply b.ext
    intro i
    change b i n = 0
    by_contra e
    exact m (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,DFinsupp.mem_support_iff.mpr e⟩)
  have van (x : W n) : x = 0 := by
    have t : DirectSum.component ℂ ℕ W n (DirectSum.lof ℂ ℕ W n x) = x := by
      rw [DirectSum.component.lof_self]
    rwa [zero,LinearMap.zero_apply,eq_comm] at t
  exact ⟨fun x y => (van x).trans (van y).symm⟩

theorem tail_of_injective [FiniteDimensional ℂ G] (e : Injective (realize j)) :
    ∀ᶠ n in atTop, Subsingleton (W n) := by
  let _ := FiniteDimensional.of_injective (realize j) e
  exact bounded_support

end WeightSystem
end
end ANNS.ChapterIV.JetTopology
