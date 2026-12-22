module

public import ANNS.ChapterIII.SamuelCramerRemainder

/-! # ANNS III.2.71–72. Weighted division of whole arrays -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}
variable {H H₁ : ℕ → ℕ} {N : Set (Multiset ι)} {ν : σ → ℕ}

variable {L J : Ideal B} {b c ε : B}

variable {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}

/-- Weighted pullback after division by a given exceptional power. -/
def Divided (f : A →+* B) (ε : B) (n : ℕ)
    (t₀ : Multiset ι → A) (g : Multiset ι → B) : Prop :=
  ∀ s, ε^n * g s = ε^s.card * f (t₀ s)

theorem divide (h : ∀ s : Multiset ι, Clears ε L n s.card (f (t₀ s))) :
    ∃ g, Divided f ε n t₀ g ∧ Weight L n g := by
  choose g e u using fun s => (h s).divide
  exact ⟨g,u,e⟩

theorem Divided.unique (h : Divided f ε n t₀ g₁) (e : Divided f ε n t₀ g₂)
    (r : ε ∈ B⁰) : g₁ = g₂ :=
  funext fun s => (mul_cancel_left_mem_nonZeroDivisors (pow_mem r n)).mp
    ((h s).trans (e s).symm)

theorem Divided.zero (h : Divided f ε n t₀ g) (r : ε ∈ B⁰)
    (e : t₀ s = 0) : g s = 0 := by
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem r n)).mp
  rw [h,e,map_zero,mul_zero,mul_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
