module

public import ANNS.ChapterIII.MonomialPairMinimum

/-! # ANNS III.2.71–72. Comparison of terms on common components stays inside the support -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open Set
open scoped Classical
set_option maxRecDepth 5000
variable {ι σ : Type} {E : Faces ι} {u v : ι → ℕ} {i j : ι}
variable {F : Faces (Option ι)} {C : Finset ι} {k l : ι} {N : ℕ}

variable {w : σ → ι → ℕ} {c : ι → ℕ}

def Sorted (A : Finset (σ × σ)) (E : Faces ι) (w : σ → ι → ℕ) (c : ι → ℕ) : Prop :=
  ∀ p : σ × σ, p ∉ A → Ordered E (active c (w p.1)) (active c (w p.2))

theorem Cross.active_pos (h : Cross E (active c u) (active c v) i j) :
    0 < c i ∧ 0 < c j := by
  constructor
  · by_contra hn
    have ht := h.2.1
    simp [active,hn] at ht
  by_contra hn
  have ht := h.2.2
  simp [active,hn] at ht

theorem active_raise (h : 0 < c i ∧ 0 < c j) (hne : i ≠ j) (u : ι → ℕ) :
    active (raise {i,j} c) (raise {i,j} u) = raise {i,j} (active c u) := by
  funext k
  cases k with
  | some k => rfl
  | none =>
    have e : 0 < c i + c j := by omega
    rw [active,pair_sum hne,pair_sum hne,pair_sum hne]
    simp [e,active,h.1,h.2]

theorem Sorted.raise {A : Finset (σ × σ)} (a : Sorted A E w c)
    (h : 0 < c i ∧ 0 < c j) (hne : i ≠ j) (t : Refines E {i,j} F) :
    Sorted A F (update {i,j} w) (Monomial.raise {i,j} c) := by
  intro p hp
  unfold update
  rw [active_raise h hne,active_raise h hne]
  exact (a p hp).raise t

theorem hit_pair (h : Pivot E w c) (hi : 0 < c i) (j : ι) :
    Hit w ({i,j} : Finset ι) :=
  fun a => ⟨i,by simp,h.supported i hi a⟩

theorem two (h : i ≠ j) : 2 ≤ ({i,j} : Finset ι).card := by simp [h]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
