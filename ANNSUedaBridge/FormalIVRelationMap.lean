module

public import ANNSUedaBridge.FormalIVEquations

/-! # ANNS IV.2.14. Transport a finite relation through a commutative square -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable {I : Type*} [Fintype I]

theorem Generated.map {f : A →+* B} {g : C →+* D}
    (p : A →+* C) (q : B →+* D) (sq : ∀ t, q (f t) = g (p t))
    {a : I → A} {x : I → B} (h : Generated f a x) : Generated g (p ∘ a) (q ∘ x) := by
  obtain ⟨k,v,y,hv,rfl⟩ := h
  refine ⟨k,fun j => p ∘ v j,q ∘ y,fun j => ?_,?_⟩
  · rw [← row_natural,hv,map_zero]
  · funext i
    simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,sq]

theorem Generated.of_matrix {f : A →+* B} {a : I → A} {x : I → B}
    {J : Type*} [Fintype J] (r : J → I → A) (b : J → B)
    (hr : ∀ j, row a (r j) = 0) (e : ∀ i, ∑ j, b j * f (r j i) = x i) :
    Generated f a x := by
  let u := (Fintype.equivFin J).symm
  refine ⟨_,r ∘ u,b ∘ u,fun j => hr _,?_⟩
  funext i
  rw [Finset.sum_apply,← e i]
  exact (Equiv.sum_comp u (fun j => b j * f (r j i))).symm

end ANNS.ChapterIV.SteinLimit
