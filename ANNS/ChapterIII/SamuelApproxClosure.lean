module

public import ANNS.ChapterIII.SamuelApproxError

/-! # ANNS III.2.71–72. Approximation to arbitrary finite precision -/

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

/-- Approximability to every finite total weight, without choosing a completion. -/
def approx (J : Ideal B) (M : Submodule B (Multiset ι → B)) :=
  ⨅ k : ℕ, M ⊔ errorSpace J k

theorem approx_iff : g ∈ approx J M ↔ ∀ k : ℕ, g ∈ M ⊔ errorSpace J k :=
  Submodule.mem_iInf _

theorem near_iff : g ∈ M ⊔ errorSpace J k ↔ ∃ y ∈ M, Weight J k (g-y) := by
  constructor
  · intro e
    obtain ⟨y,a,z,b,rfl⟩ := Submodule.mem_sup.mp e
    exact ⟨y,a,by rw [add_sub_cancel_left]; exact b⟩
  rintro ⟨y,a,b⟩
  exact Submodule.mem_sup.mpr ⟨y,a,_,b,add_sub_cancel _ _⟩

theorem approx_get (h : g ∈ approx J M) (k : ℕ) : ∃ y ∈ M, Weight J k (g-y) :=
  near_iff.mp (approx_iff.mp h k)

theorem le_approx (J : Ideal B) (M : Submodule B (Multiset ι → B)) : M ≤ approx J M :=
  le_iInf fun _ => le_sup_left

theorem approx_le (J : Ideal B) (M : Submodule B (Multiset ι → B)) (k : ℕ) :
    approx J M ≤ M ⊔ errorSpace J k := iInf_le _ k

theorem approx_mono (J : Ideal B) (e : M ≤ N) : approx J M ≤ approx J N :=
  iInf_mono fun _ => sup_le_sup e le_rfl

theorem approx_closed (J : Ideal B) (M : Submodule B (Multiset ι → B)) :
    approx J (approx J M) = approx J M := by
  refine le_antisymm (le_iInf fun k => ?_) (le_approx _ _)
  exact (approx_le _ _ k).trans (sup_le (approx_le _ _ k) le_sup_right)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
