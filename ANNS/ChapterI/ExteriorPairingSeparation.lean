module

public import ANNS.ChapterI.ComplementaryFormCoefficients
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # The actual vector/dual exterior pairing separates arbitrary-degree forms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [FiniteDimensional ℝ E] (b : Module.Basis (ι ⊕ κ) ℝ E)

/-- Complementary-degree forms and complex dual vectors detect every coefficient. -/
theorem eq_zero_of_wedge_eq_zero (a : Form E F ι)
    (h : ∀ β : Form E (F →L[ℂ] ℂ) κ,wedgeAlgebraic a β b=0) : a=0 := by
  have ha : a.toAlternatingMap=0 := by
    apply b.ext_alternating
    intro u hu
    change a (b ∘ u)=0
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
      (Sum.inl : ι → ι ⊕ κ) u Sum.inl_injective hu
    let c : Module.Basis (ι ⊕ κ) ℝ E := b.reindex σ.symm
    have hc : (c : (ι ⊕ κ) → E)=b ∘ σ := by ext j; simp [c]
    have hcu : c ∘ Sum.inl=b ∘ u := by
      rw [hc]
      funext i
      simp only [Function.comp_apply,hσ]
    by_contra hn
    obtain ⟨ℓ,hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
    have hz : wedgeAlgebraic a (complementaryForm c ℓ) c=0 := by
      rw [hc,AlternatingMap.map_perm,h,smul_zero]
    rw [wedge_complementaryForm,hcu] at hz
    exact hℓ hz
  ext v
  exact congrArg (fun f : E [⋀^ι]→ₗ[ℝ] F ↦ f v) ha

theorem coefficient_injective : Injective (coefficient (F := F) b) := by
  apply (coefficient (F := F) b).ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  apply eq_zero_of_wedge_eq_zero b a
  intro β
  rw [← coefficient_eq_wedge]
  change coefficient b a=0 at ha
  exact congrArg (fun L : Form E (F →L[ℂ] ℂ) κ →L[ℂ] ℂ ↦ L β) ha

theorem wedge_eq_iff (a a' : Form E F ι) :
    (∀ β : Form E (F →L[ℂ] ℂ) κ,wedgeAlgebraic a β b=wedgeAlgebraic a' β b) ↔ a=a' := by
  constructor
  · intro h
    apply coefficient_injective b
    ext β
    simpa only [coefficient_eq_wedge] using h β
  · rintro rfl β
    rfl

end ANNS.ExteriorPairing
