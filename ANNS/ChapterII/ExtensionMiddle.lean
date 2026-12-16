module

public import ANNS.ChapterII.ExtensionPull

/-! # ANNS II.3.47, II.3.108. Comparison with the inverse-image extension is an isomorphism. -/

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

def lift (φ : S ⟶ T) : S ⟶ seq φ.τ₃ :=
  ShortComplex.homMk φ.τ₁ (pullback.lift φ.τ₂ S.g φ.comm₂₃) (𝟙 _)
    (by
      change φ.τ₁ ≫ left _ = S.f ≫ pullback.lift _ _ _
      apply pullback.hom_ext
      · rw [Category.assoc,Category.assoc,left_fst,pullback.lift_fst,φ.comm₁₂]
      · rw [Category.assoc,Category.assoc,left_snd,pullback.lift_snd,comp_zero,S.zero])
    (by rw [Category.comp_id]; exact pullback.lift_snd _ _ _)

include h k in
theorem middle (φ : S ⟶ T) [IsIso φ.τ₁] : IsIso (lift φ).τ₂ :=
  ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' (lift φ) h (exact k φ.τ₃)
    (inferInstanceAs (IsIso φ.τ₁)) (inferInstanceAs (IsIso (𝟙 S.X₃)))

def factor (ψ : S ⟶ R) (φ : T ⟶ R) (f : S.X₁ ⟶ T.X₁) (g : S.X₃ ⟶ T.X₃)
    (hf : ψ.τ₁ = f ≫ φ.τ₁) (hg : ψ.τ₃ = g ≫ φ.τ₃) : S ⟶ seq φ.τ₃ :=
  ShortComplex.homMk (f ≫ φ.τ₁)
    (pullback.lift ψ.τ₂ (S.g ≫ g)
      (by rw [ψ.comm₂₃,hg,Category.assoc])) g
    (by
      change (f ≫ φ.τ₁) ≫ left _ = S.f ≫ pullback.lift _ _ _
      apply pullback.hom_ext
      · rw [← hf,Category.assoc,Category.assoc,left_fst,pullback.lift_fst,ψ.comm₁₂]
      · rw [← hf,Category.assoc,Category.assoc,left_snd,pullback.lift_snd,comp_zero,
          ← Category.assoc,S.zero,zero_comp])
    (pullback.lift_snd _ _ _)

end ANNS.ChapterII.YonedaExtension
