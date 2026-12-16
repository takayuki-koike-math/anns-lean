module

public import ANNS.ChapterII.DerivedNaturality

/-! # ANNS II.3.47–49. The initial terms and dimension shifting -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D) [F.Additive]

variable [PreservesFiniteLimits F] {S T : ShortComplex C}
    (hs : S.ShortExact) (ht : T.ShortExact)

def connectingZero : F.obj S.X₃ ⟶ (F.rightDerived 1).obj S.X₁ :=
  F.toRightDerivedZero.app _ ≫ derivedBoundary F hs 0

omit [PreservesFiniteLimits F] in
theorem proposition_3_47_iii_zero_naturality (φ : S ⟶ T) :
    connectingZero F hs ≫ (F.rightDerived 1).map φ.τ₁ = F.map φ.τ₃ ≫ connectingZero F ht := by
  unfold connectingZero
  rw [Category.assoc, proposition_3_47_iii_naturality F hs ht φ 0,
    ← Category.assoc, ← F.toRightDerivedZero.naturality, Category.assoc]

theorem proposition_3_47_iii_zero :
    Mono (F.map S.f) ∧ ExactPair (F.map S.f) (F.map S.g) ∧
      ExactPair (F.map S.g) (connectingZero F hs) ∧
      ExactPair (connectingZero F hs) ((F.rightDerived 1).map S.f) := by
  obtain ⟨_,h₂,h₃⟩ := proposition_3_47_iii F hs 0
  obtain ⟨he,hm⟩ := (definition_3_38_left F).mp inferInstance S hs
  refine ⟨hm,he,?_,?_⟩
  · exact h₂.transport (asIso (F.toRightDerivedZero.app _)) (asIso (F.toRightDerivedZero.app _))
      (Iso.refl _) (F.toRightDerivedZero.naturality S.g) (Category.comp_id _)
  · exact h₃.transport (asIso (F.toRightDerivedZero.app _)) (Iso.refl _) (Iso.refl _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)

variable (ha : definition_3_48 F S.X₂)

include ha in
theorem connectingZero_epi : Epi (connectingZero F hs) :=
  (proposition_3_47_iii_zero F hs).2.2.2.epi (ha 1 (by decide))

omit [PreservesFiniteLimits F] in
include ha in
theorem dimensionShift_isIso (n : ℕ) (hn : 0 < n) :
    IsIso (derivedBoundary F hs n) := by
  obtain ⟨_,h₂,h₃⟩ := proposition_3_47_iii F hs n
  have := h₂.mono (ha n hn)
  have := h₃.epi (ha (n+1) (Nat.succ_pos _))
  exact isIso_of_mono_of_epi _

def dimensionShift (hs : S.ShortExact) (ha : definition_3_48 F S.X₂)
    (n : ℕ) (hn : 0 < n) :
    (F.rightDerived n).obj S.X₃ ≅ (F.rightDerived (n+1)).obj S.X₁ := by
  have := dimensionShift_isIso F hs ha n hn
  exact asIso (derivedBoundary F hs n)

end ANNS.ChapterII
