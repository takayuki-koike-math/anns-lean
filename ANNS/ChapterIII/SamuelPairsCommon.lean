module

public import ANNS.ChapterIII.SamuelPairsLow

/-! # ANNS III.2.71–72. Shifting a relation from any small common multiple -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1040000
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

theorem under (e₁ : p l₁ + t = s) (e₂ : p l₂ + u = s) (b : s.card ≤ k) :
    ReducesTo o p G s (push t (G l₁)) (push u (G l₂)) := by
  have h₁ := a₀.head l₁ t
  have h₂ := a₀.head l₂ u
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact reduce_common (a₀.low l₁ t (by rw [← Multiset.card_add,e₁]; exact b))
    (a₀.low l₂ u (by rw [← Multiset.card_add,e₂]; exact b)) h₁ h₂

theorem common (e₁ : p l₁ + t = s) (e₂ : p l₂ + u = s)
    (a : p l₁ ≤ v) (b : p l₂ ≤ v) (c : v ≤ s) (q : v.card ≤ k) :
    ReducesTo o p G s (push t (G l₁)) (push u (G l₂)) := by
  obtain ⟨i,h⟩ := Multiset.le_iff_exists_add.mp a
  obtain ⟨j,r⟩ := Multiset.le_iff_exists_add.mp b
  obtain ⟨d,rfl⟩ := Multiset.le_iff_exists_add.mp c
  have l : t = i+d := add_left_cancel (e₁.trans (by rw [← add_assoc,← h]))
  have m : u = j+d := add_left_cancel (e₂.trans (by rw [← add_assoc,← r]))
  rw [l,m,push_right,push_right j]
  exact (a₀.under h.symm r.symm q).push_by d

end Prepared

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
