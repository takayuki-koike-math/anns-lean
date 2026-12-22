module

public import ANNS.ChapterIII.SerrePrimal

/-! # ANNS III.2.132. Separating the unreduced quotient by the opposite map -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology Function Set

variable {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module ℂ (F n)]
    [∀ n, TopologicalSpace (F n)]
    (D : ∀ n, F n →L[ℂ] F (n+1)) (h : ∀ n, (D (n+1)).comp (D n) = 0)
    (j : ℕ)

variable [∀ n, IsTopologicalAddGroup (F n)] [∀ n, PolynormableSpace ℂ (F n)]

theorem group_polynormable : PolynormableSpace ℂ (Group D h j) :=
  (Frechet.quotient_withSeminorms
    (PolynormableSpace.withSeminorms ℂ (cycles (delta D) j))
    (boundaries (delta D) (square D h) j)).toPolynormableSpace

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (u : W →ₗ[ℂ] StrongDual ℂ V) (v : V →ₗ[ℂ] StrongDual ℂ W)
    (ev : ∀ x y, u y x = v x y)

include ev in
theorem separated_of_injective (hi : Injective u) : T2Space W := by
  let f : W → (V → ℂ) := fun y x ↦ v x y
  have hf : Continuous f := continuous_pi fun x ↦ (v x).continuous
  apply T2Space.of_injective_continuous _ hf
  intro y z he
  apply hi
  apply ContinuousLinearMap.ext
  intro x
  rw [ev,ev]
  exact congrFun he x

include ev in
theorem paired_iff [PolynormableSpace ℂ W] (hu : Surjective u) (hv : Surjective v) :
    Bijective u ↔ T2Space W := by
  refine ⟨fun hi ↦ separated_of_injective u v ev hi.1,fun ht ↦ ⟨?_,hu⟩⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  by_contra hn
  obtain ⟨L,hL⟩ := DualPair.exists_dual_eq_one hn
  obtain ⟨x,rfl⟩ := hv L
  rw [← ev,hy,zero_apply] at hL
  exact zero_ne_one hL

end ANNS.ChapterIII.DolbeaultQuotient
