module

public import Mathlib.RingTheory.Flat.Basic

/-! # II.3.105. Exactness on tensors supported on a flat summand -/

@[expose] public section
noncomputable section
namespace ANNS.ChapterII.Ringed.Descent.Twist
open scoped TensorProduct

variable {R A B C E P : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup E] [AddCommGroup P]
  [Module R A] [Module R B] [Module R C] [Module R E] [Module R P]

theorem commute_tensors (f : A →ₗ[R] B) (l : E →ₗ[R] P) (a : A ⊗[R] E) :
    f.rTensor P (l.lTensor A a) = l.lTensor B (f.rTensor E a) := by
  induction a using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]

variable [Module.Flat R P]

theorem fixed_exact (f : A →ₗ[R] B) (g : B →ₗ[R] C) (he : Function.Exact f g)
    (a : B ⊗[R] E) (ha : g.rTensor E a = 0) (l : E →ₗ[R] P) (r : P →ₗ[R] E)
    (h : (r.comp l).lTensor B a = a) : ∃ b, f.rTensor E b = a := by
  obtain ⟨b,hb⟩ := (Module.Flat.rTensor_exact P he (l.lTensor B a)).mp
    (by rw [commute_tensors,ha,map_zero])
  exact ⟨r.lTensor A b,by rw [commute_tensors,hb,← LinearMap.lTensor_comp_apply,h]⟩

theorem fixed_inj (f : A →ₗ[R] B) (he : Function.Injective f)
    (a : A ⊗[R] E) (ha : f.rTensor E a = 0) (l : E →ₗ[R] P) (r : P →ₗ[R] E)
    (h : (r.comp l).lTensor A a = a) : a = 0 := by
  have hz : l.lTensor A a = 0 := Module.Flat.rTensor_preserves_injective_linearMap f he
    (by rw [commute_tensors,ha,map_zero,map_zero])
  exact h.symm.trans (by rw [LinearMap.lTensor_comp_apply,hz,map_zero])

end ANNS.ChapterII.Ringed.Descent.Twist
