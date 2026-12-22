module

public import ANNS.ChapterIII.MonomialPairDecrease

/-! # ANNS III.2.71–72. The number of pairs at the largest discrepancy strictly decreases -/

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

def peaks (E : Faces ι) (u v : ι → ℕ) (N : ℕ) : Set (ι × ι) :=
  {p | Cross E u v p.1 p.2 ∧ N ≤ score u v p.1 p.2}

theorem Bounds.peaks_ssubset (hn : Bounds E u v N) (h : Cross E u v i j)
    (hs : N ≤ score u v i j) (t : Refines E {i,j} F) :
    peaks F (raise {i,j} u) (raise {i,j} v) N ⊂
      Prod.map some some '' peaks E u v N := by
  constructor
  · rintro ⟨a,b⟩ ⟨hc,hb⟩
    rcases h.lower t hc with ⟨k,l,hk,rfl,rfl⟩|⟨k,l,hk,he⟩
    · exact ⟨(k,l),⟨hk,hb⟩,rfl⟩
    exact ((he.trans_le (hn _ _ hk)).not_ge hb).elim
  intro he
  have hp : (i,j) ∈ peaks E u v N := ⟨h,hs⟩
  exact t.separate (he (mem_image_of_mem (Prod.map some some) hp)).1.1

theorem Bounds.drop [Finite ι] (hn : Bounds E u v N) (h : Cross E u v i j)
    (hs : N ≤ score u v i j) (t : Refines E {i,j} F) :
    (peaks F (raise {i,j} u) (raise {i,j} v) N).ncard < (peaks E u v N).ncard :=
  (ncard_lt_ncard (hn.peaks_ssubset h hs t)).trans_le (ncard_image_le (s := peaks E u v N))

theorem bound [Finite ι] (E : Faces ι) (u v : ι → ℕ) : ∃ N, Bounds E u v N := by
  let _ := Fintype.ofFinite ι
  refine ⟨∑ p : ι × ι, score u v p.1 p.2,?_⟩
  intro i j _
  exact Finset.single_le_sum (f := fun p : ι × ι => score u v p.1 p.2)
    (fun p _ => Nat.zero_le _) (Finset.mem_univ (i,j))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
