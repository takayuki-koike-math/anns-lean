module

public import Mathlib.RingTheory.AdicCompletion.Exactness

/-! Exactness of adic completion for an arbitrary map followed by a surjection. The first map need not be injective. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] (I : Ideal R)
variable {V W Z : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
variable [Module R V] [Module R W] [Module R Z]
variable (f : V →ₗ[R] W) (g : W →ₗ[R] Z)

theorem exact_map [IsNoetherianRing R] [Module.Finite R W]
    (h : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I g) := by
  have ex : Function.Exact f.range.subtype g :=
    fun w => (h w).trans ⟨fun t => ⟨⟨w,t⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩
  have e := AdicCompletion.map_exact (I := I) f.range.subtype_injective ex hg
  have eq : f.range.subtype.comp f.rangeRestrict = f := by ext; rfl
  intro w
  apply (e w).trans
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := AdicCompletion.map_surjective I
      (f := f.rangeRestrict) (by rintro ⟨y,z,hz⟩; exact ⟨z,Subtype.ext hz⟩) v
    exact ⟨x,by rw [AdicCompletion.map_comp_apply,eq]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨AdicCompletion.map I f.rangeRestrict x,by rw [AdicCompletion.map_comp_apply,eq]⟩

theorem reduce_map {n : ℕ} {x : AdicCompletion I V} {v : V}
    (h : x.val n = Submodule.Quotient.mk v) :
    (AdicCompletion.map I f x).val n = Submodule.Quotient.mk (f v) := by
  rw [AdicCompletion.map_val_apply,h]
  rfl
end Oka.Grauert.FormalComparison
