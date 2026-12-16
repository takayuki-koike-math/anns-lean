module

public import ANNS.ChapterII.ExtensionAdjust

/-! # ANNS II.3.47, II.3.108. Compatibility of the endpoint maps with Ext¹ is sufficient as well as necessary. -/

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
variable [EnoughInjectives C]

abbrev embedding (A : C) :=
  ShortComplex.mk (Injective.ι A) (cokernel.π (Injective.ι A)) (cokernel.condition _)

omit [HasExt.{w} C] in
theorem embedded (A : C) : (embedding A).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι A)))
    (inferInstanceAs (Mono (Injective.ι A))) (inferInstanceAs (Epi (cokernel.π (Injective.ι A))))

theorem exists_middle (f : S.X₁ ⟶ T.X₁) (g : S.X₃ ⟶ T.X₃)
    (e : h.extClass.comp (Ext.mk₀ f) (add_zero 1) = (Ext.mk₀ g).comp k.extClass (zero_add 1)) :
    ∃ b : S.X₂ ⟶ T.X₂, f ≫ T.f = S.f ≫ b ∧ b ≫ T.g = S.g ≫ g := by
  let R := embedding T.X₁
  have r : R.ShortExact := embedded _
  have : Injective R.X₂ := inferInstanceAs (Injective (Injective.under T.X₁))
  obtain ⟨φ,hφ⟩ := extend (R := R) k (𝟙 T.X₁)
  have hi : IsIso φ.τ₁ := hφ ▸ (inferInstanceAs (IsIso (𝟙 T.X₁)))
  obtain ⟨ψ,hf,hg⟩ := into h r _ _ (compose h k r f g φ e)
  exact cancel k r ψ φ f g hf hg

theorem morphism_iff (f : S.X₁ ⟶ T.X₁) (g : S.X₃ ⟶ T.X₃) :
    h.extClass.comp (Ext.mk₀ f) (add_zero 1) = (Ext.mk₀ g).comp k.extClass (zero_add 1) ↔
      ∃ b : S.X₂ ⟶ T.X₂, f ≫ T.f = S.f ≫ b ∧ b ≫ T.g = S.g ≫ g := by
  refine ⟨exists_middle h k f g,?_⟩
  rintro ⟨b,hf,hg⟩
  exact natural h k (ShortComplex.homMk f b g hf hg)

theorem iso_iff (f : S.X₁ ≅ T.X₁) (g : S.X₃ ≅ T.X₃) :
    h.extClass.comp (Ext.mk₀ f.hom) (add_zero 1) = (Ext.mk₀ g.hom).comp k.extClass (zero_add 1) ↔
      ∃ b : S.X₂ ≅ T.X₂, f.hom ≫ T.f = S.f ≫ b.hom ∧ b.hom ≫ T.g = S.g ≫ g.hom := by
  rw [morphism_iff]
  constructor
  · rintro ⟨b,hf,hg⟩
    have : IsIso b := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
      (ShortComplex.homMk f.hom b g.hom hf hg) h k
      (inferInstanceAs (IsIso f.hom)) (inferInstanceAs (IsIso g.hom))
    exact ⟨asIso b,hf,hg⟩
  · rintro ⟨b,hf,hg⟩
    exact ⟨b.hom,hf,hg⟩

end ANNS.ChapterII.YonedaExtension
