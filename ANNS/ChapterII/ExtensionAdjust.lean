module

public import ANNS.ChapterII.ExtensionClass

/-! # ANNS II.3.47, II.3.108. A map of endpoints lifts across an extension with injective middle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.YonedaExtension

open CategoryTheory.Abelian
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]
    {S T R : ShortComplex C} {A B D : C} (h : S.ShortExact) (k : T.ShortExact)
variable [HasExt.{w} C]

def adjust (ψ : S ⟶ T) (p : S.X₃ ⟶ T.X₃) (t : S.X₃ ⟶ T.X₂)
    (ht : t ≫ T.g = ψ.τ₃ - p) : S ⟶ T :=
  ShortComplex.homMk ψ.τ₁ (ψ.τ₂ - S.g ≫ t) p
    (by rw [Preadditive.comp_sub,← Category.assoc,S.zero,zero_comp,sub_zero,ψ.comm₁₂])
    (by rw [Preadditive.sub_comp,ψ.comm₂₃,Category.assoc,ht,Preadditive.comp_sub,
      sub_sub_cancel])

theorem natural (ψ : S ⟶ T) :
    h.extClass.comp (Ext.mk₀ ψ.τ₁) (add_zero 1) = boundary k _ ψ.τ₃ :=
  ShortComplex.ShortExact.extClass_naturality h k ψ

theorem into [Injective T.X₂] (f : S.X₁ ⟶ T.X₁) (g : S.X₃ ⟶ T.X₃)
    (e : h.extClass.comp (Ext.mk₀ f) (add_zero 1) = boundary k _ g) :
    ∃ ψ : S ⟶ T, ψ.τ₁ = f ∧ ψ.τ₃ = g := by
  obtain ⟨ψ,rfl⟩ := extend h f
  obtain ⟨t,ht⟩ := (boundary_eq k ψ.τ₃ g).mp ((natural h k ψ).symm.trans e)
  exact ⟨adjust ψ g t ht,rfl,rfl⟩

theorem compose (r : R.ShortExact)
    (f : S.X₁ ⟶ T.X₁) (g : S.X₃ ⟶ T.X₃) (φ : T ⟶ R)
    (e : h.extClass.comp (Ext.mk₀ f) (add_zero 1) = boundary k _ g) :
    h.extClass.comp (Ext.mk₀ (f ≫ φ.τ₁)) (add_zero 1) = boundary r _ (g ≫ φ.τ₃) := by
  rw [← Ext.mk₀_comp_mk₀,← Ext.comp_assoc_of_third_deg_zero,e,boundary_apply,boundary_apply,
    Ext.comp_assoc_of_third_deg_zero,ShortComplex.ShortExact.extClass_naturality k r φ,
    ← Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀]

end ANNS.ChapterII.YonedaExtension
