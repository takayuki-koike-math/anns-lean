module

public import ANNSUeda.Suspension.Koenigs

/-! # ANNS III.3.7. Fixed points, multipliers, and coordinate independence -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


/-- Nonconstant as a germ at the fixed point. -/
structure Fixed (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  zero : f 0 = 0
  nonconstant : ¬ ∀ᶠ z in 𝓝 (0:ℂ), f z = 0

abbrev multiplier (f : ℂ → ℂ) := deriv f 0
def Attracting (f : ℂ → ℂ) : Prop := ‖multiplier f‖ < 1
def Repelling (f : ℂ → ℂ) : Prop := 1 < ‖multiplier f‖
def Neutral (f : ℂ → ℂ) : Prop := ‖multiplier f‖ = 1
def Superattracting (f : ℂ → ℂ) : Prop := multiplier f = 0
def RationalNeutral (f : ℂ → ℂ) : Prop :=
  Neutral f ∧ ∃ q : ℕ, 0 < q ∧ multiplier f ^ q = 1
def IrrationalNeutral (f : ℂ → ℂ) : Prop :=
  Neutral f ∧ ∀ q : ℕ, 0 < q → multiplier f ^ q ≠ 1

theorem types (f : ℂ → ℂ) : Attracting f ∨ Repelling f ∨ RationalNeutral f ∨ IrrationalNeutral f := by
  rcases lt_trichotomy ‖multiplier f‖ 1 with a|a|a
  · exact .inl a
  · by_cases p : ∃ q : ℕ, 0 < q ∧ multiplier f ^ q = 1
    · exact .inr (.inr (.inl ⟨a,p⟩))
    exact .inr (.inr (.inr ⟨a,fun q u v => p ⟨q,u,v⟩⟩))
  exact .inr (.inl a)

theorem super_attracting (hs : Superattracting f) : Attracting f := by
  unfold Attracting
  rw [hs,norm_zero]
  exact zero_lt_one

theorem multiplier_conjugate (hf : Fixed f) (hg : Fixed g)
    (ha : AnalyticAt ℂ h 0) (h0 : h 0 = 0) (hi : deriv h 0 ≠ 0)
    (he : f ∘ h =ᶠ[𝓝 0] h ∘ g) : multiplier f = multiplier g := by
  have u := he.deriv_eq
  rw [deriv_comp _ (h0.symm ▸ hf.analytic.differentiableAt) ha.differentiableAt,
    deriv_comp _ (hg.zero.symm ▸ ha.differentiableAt) hg.analytic.differentiableAt,
    hg.zero,h0,mul_comm (deriv h 0)] at u
  exact mul_right_cancel₀ hi u

theorem conjugate_iterates {S : Set ℂ} (hs : MapsTo g S S)
    (he : EqOn (f ∘ h) (h ∘ g) S) (n : ℕ) : EqOn (f^[n] ∘ h) (h ∘ g^[n]) S := by
  intro w hw
  induction n with
  | zero => rfl
  | succ n ih =>
    change f^[n+1] (h w) = h (g^[n+1] w)
    rw [iterate_succ',iterate_succ',comp_apply,comp_apply,show f^[n] (h w) = h (g^[n] w) from ih]
    exact he (hs.iterate n hw)

end
end ANNS.ChapterIII.Dynamics
