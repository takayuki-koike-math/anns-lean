module

public import ANNS.ChapterII.ExtensionMiddle

/-! # ANNS II.3.47, II.3.108. Recover a middle arrow from compatible maps to an auxiliary extension. -/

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

include k in
theorem cancel (r : R.ShortExact) (ψ : S ⟶ R) (φ : T ⟶ R) [IsIso φ.τ₁]
    (f : S.X₁ ⟶ T.X₁) (g : S.X₃ ⟶ T.X₃)
    (hf : ψ.τ₁ = f ≫ φ.τ₁) (hg : ψ.τ₃ = g ≫ φ.τ₃) :
    ∃ b : S.X₂ ⟶ T.X₂, f ≫ T.f = S.f ≫ b ∧ b ≫ T.g = S.g ≫ g := by
  have hi := middle k r φ
  let e := factor ψ φ f g hf hg
  refine ⟨e.τ₂ ≫ inv (lift φ).τ₂,?_,?_⟩
  · rw [← cancel_mono (lift φ).τ₂,Category.assoc,Category.assoc,Category.assoc,
      IsIso.inv_hom_id,Category.comp_id,← (lift φ).comm₁₂,← Category.assoc]
    exact e.comm₁₂
  · have he : inv (lift φ).τ₂ ≫ T.g = (seq φ.τ₃).g := by
      rw [IsIso.inv_comp_eq]
      exact (Category.comp_id T.g).symm.trans (lift φ).comm₂₃.symm
    rw [Category.assoc,he]
    exact e.comm₂₃

include h in
theorem extend [Injective R.X₂] (f : S.X₁ ⟶ R.X₁) :
    ∃ ψ : S ⟶ R, ψ.τ₁ = f := by
  have := h.mono_f
  have := h.epi_g
  let b := Injective.factorThru (f ≫ R.f) S.f
  have hb : S.f ≫ b = f ≫ R.f := Injective.comp_factorThru _ _
  have he : S.f ≫ b ≫ R.g = 0 := by rw [← Category.assoc,hb,Category.assoc,R.zero,comp_zero]
  exact ⟨ShortComplex.homMk f b (h.exact.desc _ he) hb.symm (h.exact.g_desc _ he).symm,rfl⟩

end ANNS.ChapterII.YonedaExtension
