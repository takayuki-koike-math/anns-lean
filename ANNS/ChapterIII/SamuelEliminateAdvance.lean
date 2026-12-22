module

public import ANNS.ChapterIII.SamuelEliminateRemove

/-! # ANNS III.2.71–72. Eliminating a position in the approximable submodule -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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
variable [Fintype σ]
namespace Prepared

variable (a₀ : Prepared o p G k)
include a₀

theorem advance (h : g ∈ level G n (fromRow o p G s))
    (u : g s ∈ maximalIdeal B ^ (n+1)) : g ∈ level G n (later o p G s) := by
  apply (level_closed _ _ _).le
  apply approx_iff.mpr
  intro d
  obtain ⟨y,v,t⟩ := approx_get h (max d (n+1+s.card))
  have q := (t.mono (le_max_right _ _)) s
  rw [Pi.sub_apply,Nat.add_sub_cancel,Submodule.sub_mem_iff_right _ u] at q
  apply near_iff.mpr
  refine ⟨y,?_,t.mono (le_max_left _ _)⟩
  obtain ⟨x,b,z,c,rfl⟩ := Submodule.mem_sup.mp v
  rw [Pi.add_apply,Submodule.add_mem_iff_left _ (eval_smul c s)] at q
  exact Submodule.add_mem _ (a₀.remove b q) (level_right c)

end Prepared

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
