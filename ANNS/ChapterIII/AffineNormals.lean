module

public import ANNS.ChapterIII.AffineArrangement
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Finite equations with controlled distances from the origin

For each affine flat choose a supporting functional on the quotient
by its direction. Adding it to normalized signed coordinate equations
ensures that the new walls stay far away whenever the flat does.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Flats

variable {P : Submodule ℝ E} {x a : E}


theorem norming (a : E) :
    ∃ g : E →L[ℝ] ℝ, (∀ x, ‖g x‖ ≤ ‖x‖) ∧ g a = ‖a‖ := by
  by_cases h : ‖a‖ = 0
  · exact ⟨0,by simp,by simp [h]⟩
  obtain ⟨g,hg,he⟩ := exists_dual_vector ℝ a h
  exact ⟨g,fun x => (g.le_opNorm x).trans (by rw [hg,one_mul]),he⟩

theorem signed (f : E →L[ℝ] ℝ) (a : E) :
    ∃ g : E →L[ℝ] ℝ, (∀ x, ‖g x‖ ≤ ‖x‖) ∧ 0 ≤ g a ∧
      (∀ x, g x = g a ↔ f x = f a) := by
  let c := ‖f‖ + 1
  have hc : 0 < c := by unfold c; positivity
  let l := c⁻¹ • f
  have he (x : E) : l x = l a ↔ f x = f a := by
    simp [l,hc.ne']
  have h (x : E) : ‖l x‖ ≤ ‖x‖ := by
    rw [show l x = c⁻¹ • f x from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le]
    exact (inv_mul_le_iff₀ hc).mpr ((f.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x)))
  rcases le_total 0 (l a) with hl|hl
  · exact ⟨l,h,hl,he⟩
  refine ⟨-l,fun x => by simpa using h x,by simpa using hl,?_⟩
  intro x
  simpa using he x

variable [FiniteDimensional ℝ E]

theorem coordinates (a : E) :
    ∃ (n : ℕ) (f : Option (Fin n) → E →L[ℝ] ℝ),
      (∀ x, x = a ↔ ∀ i, f i x = f i a) ∧
      ∀ i x, f i x = f i a → ‖a‖ ≤ 2 * ‖x‖ := by
  let e := (Module.finBasis ℝ E).equivFunL
  let g (i : Fin (Module.finrank ℝ E)) :=
    (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  choose u hu hu' hh using fun i => signed (g i) a
  obtain ⟨h,h₁,h₂⟩ := norming a
  let f : Option (Fin (Module.finrank ℝ E)) → E →L[ℝ] ℝ
    | none => h
    | some i => h + u i
  refine ⟨_,f,?_,?_⟩
  · intro x
    refine ⟨fun hx _ => by rw [hx],?_⟩
    intro hx
    apply e.injective
    funext i
    exact (hh i x).mp (add_left_cancel (a := h x)
      ((hx (some i)).trans (congrArg (· + (u i) a) (show h a = h x from (hx none).symm))))
  rintro (_|i) x hx
  · change h x = h a at hx
    have hl := (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (h₁ x))
    linarith [norm_nonneg x]
  change h x + u i x = h a + u i a at hx
  have h₃ : h x ≤ ‖x‖ := (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (h₁ x))
  have h₄ : u i x ≤ ‖x‖ := (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hu i x))
  linarith [hu' i]

end Flats
end ANNS.ChapterIII.Triangulations
