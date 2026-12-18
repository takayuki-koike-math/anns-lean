module

public import ANNS.ChapterIII.CoordinateFactors

/-! # ANNS III.2.63. Removing all required integer coordinate powers at once -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.WeightedIntegral

open Filter Set Metric MeasureTheory Hardy
open scoped Topology Classical ENat NNReal ENNReal

variable {ι : Type} [Fintype ι] {f g : W ι → ℂ} {r s C a b : ℝ} {k n : ℕ}

variable {z : ι → ℂ} {γ : ι → ℝ} {φ : (ι → ℂ) → EReal} {u : (ι → ℂ) → ℂ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder

theorem monomial_dvd {α : ι → ℕ} {a : HolGerm (W ι)}
    (h : ∀ j, (α j : ℕ∞) ≤ emultiplicity (axis j) a) : monomial α ∣ a := by
  let := Weierstrass.theorem_1_33 (W ι)
  apply Finset.prod_dvd_of_isRelPrime
  · intro i _ j _ hij
    exact ((axis_prime i).irreducible.isRelPrime_iff_not_dvd.mpr (distinct hij)).pow
  exact fun j _ ↦ pow_dvd_iff_le_emultiplicity.mpr (h j)

theorem monomial_germ (α : ι → ℕ) :
    (monomial α).val = ((mono α : W ι → ℂ) : Germ (𝓝 (0 : W ι)) ℂ) := by
  change (Oka.holSubring (W ι)).subtype (∏ j, axis j ^ α j) = _
  rw [map_prod]
  have he : mono α = ∏ j, (param j) ^ α j := funext fun x ↦ by
    rw [Finset.prod_apply]
    simp [mono,param]
  rw [he,Germ.coe_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_pow,Germ.coe_pow]
  rfl

def Orders (γ : ι → ℝ) (u : (ι → ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) : Prop :=
  ∀ j, (⌊γ j⌋₊ : ℕ∞) ≤ emultiplicity (axis j) (germ u hu)

theorem remove_all (hu : AnalyticAt ℂ u 0) (ho : Orders γ u hu) :
    ∃ g : (ι → ℂ) → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ v in 𝓝 0, u v = (∏ j, v j ^ ⌊γ j⌋₊) * g v := by
  obtain ⟨b,hb⟩ := monomial_dvd (α := fun j ↦ ⌊γ j⌋₊) ho
  exact ⟨Restriction b,restriction_analytic b,germ_eq_near hu (monomial_germ _) hb⟩

end ANNS.ChapterIII.WeightedIntegral
