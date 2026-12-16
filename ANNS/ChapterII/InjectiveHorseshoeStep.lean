module

public import ANNS.ChapterII.SplitInjectiveComplex
public import ANNS.ChapterII.ShortExactQuotient

/-! # ANNS II.3.47(iii). One step of a simultaneous injective resolution -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ANNS.ChapterII

universe u v

namespace Horseshoe

variable {C : Type u} [Category.{v} C] [Abelian C]

abbrev Row (C : Type u) [Category.{v} C] [Abelian C] :=
  {S : ShortComplex C // S.ShortExact}

variable [EnoughInjectives C] (S : Row C)

abbrev target : ShortComplex C :=
  standardSplit (Injective.under S.val.X₁) (Injective.under S.val.X₃)

theorem target_injective : Injective (target S) := split_injective _ _

theorem target_exact : (target S).ShortExact := standardSplit_shortExact _ _

/-- Extend the map on the first term to the middle term by injectivity. -/
def inclusion : S.val ⟶ target S := by
  have := S.property.mono_f
  exact intoSplit (Injective.factorThru (Injective.ι S.val.X₁) S.val.f) (Injective.ι S.val.X₃)

theorem inclusion_left : (inclusion S).τ₁ = Injective.ι S.val.X₁ := by
  have := S.property.mono_f
  exact Injective.comp_factorThru _ _

instance inclusion_mono : Mono (inclusion S) := by
  have h₁ : Mono (inclusion S).τ₁ := by rw [inclusion_left]; infer_instance
  have h₃ : Mono (inclusion S).τ₃ := inferInstanceAs (Mono (Injective.ι S.val.X₃))
  have := S.property.mono_f
  have := (target_exact S).mono_f
  exact mono_components _ h₁ (mono_τ₂_of_exact_of_mono _ S.property.exact) h₃

def nextRow : Row C := ⟨cokernel (inclusion S),
  quotient_shortExact _ S.property (target_exact S)⟩

def rows : ℕ → Row C
  | 0 => S
  | n+1 => nextRow (rows n)

abbrev term (n : ℕ) := target (rows S n)

theorem term_injective (n : ℕ) : Injective (term S n) := target_injective _

theorem term_split (n : ℕ) : Nonempty (term S n).Splitting :=
  ⟨ShortComplex.Splitting.ofHasBinaryBiproduct _ _⟩

theorem term_left (n : ℕ) : Injective (term S n).X₁ :=
  Injective.injective_under _

theorem term_right (n : ℕ) : Injective (term S n).X₃ :=
  Injective.injective_under _

theorem term_middle (n : ℕ) : Injective (term S n).X₂ := by
  change Injective (Injective.under _ ⊞ Injective.under _)
  infer_instance

end Horseshoe

end ANNS.ChapterII
