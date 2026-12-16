module

public import ANNS.ChapterII.ResolutionRowColumns
public import ANNS.ChapterII.ResolutionSignInjective

/-! # ANNS II.3.47, II.3.49, II.3.80. Simultaneous lift to the injective horseshoe, without termwise exactness. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.ResolutionRow

universe u v w z

open HomologicalComplex ResolutionCycles ResolutionSign ShortComplex Horseshoe
attribute [local instance] DerivedSquare.proj1 DerivedSquare.proj2 DerivedSquare.proj3
variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D]
    {S : ShortComplex C} {K : ShortComplex (CochainComplex C ℕ)}
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    (hS : S.ShortExact) (a : S ⟶ (columns K).X 0)
    (r₁ : IsAcyclicResolution F K.X₁ a.τ₁)
    (r₂ : IsAcyclicResolution F K.X₂ a.τ₂)
    (r₃ : IsAcyclicResolution F K.X₃ a.τ₃)

include r₁ r₂ r₃ in
theorem lifts :
    ∃ φ : columns K ⟶ (resolution ⟨S,hS⟩).cocomplex,
      a ≫ φ.f 0 = (resolution ⟨S,hS⟩).ι.f 0 :=
  lift_resolution (K := columns K) (columns_mono a r₁.mono r₂.mono r₃.mono)
    (columns_first a r₁.first r₂.first r₃.first)
    (fun i ↦ columns_exact i.succ (r₁.exact i) (r₂.exact i) (r₃.exact i)) _

def comparison : K ⟶ Horseshoe.sequence ⟨S,hS⟩ where
  τ₁ := appliedMap π₁ (lifts F hS a r₁ r₂ r₃).choose
  τ₂ := appliedMap π₂ (lifts F hS a r₁ r₂ r₃).choose
  τ₃ := appliedMap π₃ (lifts F hS a r₁ r₂ r₃).choose
  comm₁₂ := by
    apply HomologicalComplex.hom_ext
    intro i
    exact ((lifts F hS a r₁ r₂ r₃).choose.f i).comm₁₂
  comm₂₃ := by
    apply HomologicalComplex.hom_ext
    intro i
    exact ((lifts F hS a r₁ r₂ r₃).choose.f i).comm₂₃

theorem comparison_left :
    a.τ₁ ≫ (comparison F hS a r₁ r₂ r₃).τ₁.f 0 = (left ⟨S,hS⟩).ι.f 0 := by
  unfold left
  erw [projectResolution_zero]
  exact congrArg ShortComplex.Hom.τ₁ (lifts F hS a r₁ r₂ r₃).choose_spec

theorem comparison_right :
    a.τ₃ ≫ (comparison F hS a r₁ r₂ r₃).τ₃.f 0 = (right ⟨S,hS⟩).ι.f 0 := by
  unfold right
  erw [projectResolution_zero]
  exact congrArg ShortComplex.Hom.τ₃ (lifts F hS a r₁ r₂ r₃).choose_spec

end ANNS.ChapterII.ResolutionRow
