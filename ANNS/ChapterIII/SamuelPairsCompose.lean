module

public import ANNS.ChapterIII.SamuelPairsBasic

/-! # ANNS III.2.71–72. Composition and monomial multiplication of elimination steps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
variable [IsLocalRing B] {o : MonomialOrder ι} {l l₁ l₂ : σ} {g₀ : Multiset ι → B}

def ReducesTo (o : MonomialOrder ι) (p : σ → Multiset ι) (G : σ → Multiset ι → B)
    (s : Multiset ι) (g₁ g₂ : Multiset ι → B) : Prop :=
  ∃ b : B, g₁ - b • g₂ ∈ reductions o p G s

theorem ReducesTo.refl : ReducesTo o p G s g g :=
  ⟨1,by rw [one_smul,sub_self]; exact Submodule.zero_mem _⟩

theorem ReducesTo.trans (a : ReducesTo o p G s g₀ g₁) (b : ReducesTo o p G s g₁ g₂) :
    ReducesTo o p G s g₀ g₂ := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,t⟩ := b
  refine ⟨x*y,?_⟩
  have e := Submodule.add_mem _ h ((reductions o p G s).smul_mem x t)
  rwa [smul_sub,← mul_smul,sub_add_sub_cancel] at e

theorem ReducesTo.push_by (h : ReducesTo o p G s g₁ g₂) (t : Multiset ι) :
    ReducesTo o p G (s+t) (push t g₁) (push t g₂) := by
  obtain ⟨b,d⟩ := h
  refine ⟨b,?_⟩
  rw [← map_smul,← map_sub]
  exact reductions_push d t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
