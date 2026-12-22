module

public import ANNS.ChapterIII.MonomialPairOrder

/-! # ANNS III.2.71–72. New crossings have strictly smaller total discrepancy -/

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

def score (u v : ι → ℕ) (i j : ι) : ℕ := (u i - v i) + (v j - u j)

theorem Cross.pos (h : Cross E u v i j) : 0 < score u v i j := by
  obtain ⟨_,hu,hv⟩ := h
  unfold score
  omega

def Bounds (E : Faces ι) (u v : ι → ℕ) (N : ℕ) : Prop :=
  ∀ i j, Cross E u v i j → score u v i j ≤ N

theorem Cross.lower (h : Cross E u v i j) (t : Refines E {i,j} F)
    {a b : Option ι} (g : Cross F (raise {i,j} u) (raise {i,j} v) a b) :
    (∃ k l, Cross E u v k l ∧ a = some k ∧ b = some l) ∨
    ∃ k l, Cross E u v k l ∧ score (raise {i,j} u) (raise {i,j} v) a b < score u v k l := by
  have he := h.ne
  obtain ⟨_,h₁,h₂⟩ := h
  cases a <;> cases b
  · exact (g.ne rfl).elim
  · rename_i l
    refine Or.inr ⟨i,l,⟨t.exceptional g.1 (by simp),h₁,g.2.2⟩,?_⟩
    rw [score,pair_sum he,pair_sum he,score]
    simp only [raise]
    have hg := g.2.1
    rw [pair_sum he,pair_sum he] at hg
    omega
  · rename_i k
    refine Or.inr ⟨k,j,⟨(t.exceptional g.1.symm (by simp)).symm,g.2.1,h₂⟩,?_⟩
    rw [score,pair_sum he,pair_sum he,score]
    simp only [raise]
    have hg := g.2.2
    rw [pair_sum he,pair_sum he] at hg
    omega
  rename_i k l
  exact Or.inl ⟨k,l,⟨t.old g.1,g.2⟩,rfl,rfl⟩

theorem Bounds.keep (hn : Bounds E u v N) (h : Cross E u v i j)
    (t : Refines E {i,j} F) : Bounds F (raise {i,j} u) (raise {i,j} v) N := by
  intro a b g
  rcases h.lower t g with ⟨k,l,hk,rfl,rfl⟩|⟨k,l,hk,hs⟩
  · exact hn _ _ hk
  exact hs.le.trans (hn _ _ hk)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
