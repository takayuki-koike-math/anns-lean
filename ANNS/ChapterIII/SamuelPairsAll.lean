module

public import ANNS.ChapterIII.SamuelPairsCommon

/-! # ANNS III.2.71–72. Elimination of every pair using small divisors and their least common multiple -/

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

theorem pair (e₁ : p l₁ + t = s) (e₂ : p l₂ + u = s) :
    ReducesTo o p G s (push t (G l₁)) (push u (G l₂)) := by
  obtain ⟨i,a,h⟩ := a₀.divisor l₁
  obtain ⟨j,b,r⟩ := a₀.divisor l₂
  have a₁ : p l₁ ≤ s := Multiset.le_iff_exists_add.mpr ⟨t,e₁.symm⟩
  have b₁ : p l₂ ≤ s := Multiset.le_iff_exists_add.mpr ⟨u,e₂.symm⟩
  obtain ⟨v,l⟩ := Multiset.le_iff_exists_add.mp (a.trans a₁)
  obtain ⟨w,m⟩ := Multiset.le_iff_exists_add.mp (b.trans b₁)
  have q : (p i ⊔ p j).card ≤ k := by
    have z : p i ⊔ p j ≤ p i+p j := sup_le
      (Multiset.le_iff_exists_add.mpr ⟨_,rfl⟩)
      (Multiset.le_iff_exists_add.mpr ⟨_,add_comm _ _⟩)
    have e := Multiset.card_le_card z
    rw [Multiset.card_add] at e
    omega
  exact (a₀.common e₁ l.symm le_rfl a a₁ (a₀.within _)).trans
    ((a₀.common l.symm m.symm le_sup_left le_sup_right
      (sup_le (a.trans a₁) (b.trans b₁)) q).trans
        (a₀.common m.symm e₂ b le_rfl b₁ (a₀.within _)))

end Prepared

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
