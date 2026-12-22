module

public import ANNS.ChapterIII.SamuelBoxRank

/-! # ANNS III.2.71–72. Recovering the first difference from weighted counts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}



variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B}
variable {w : Transport β ι}
variable {L : List ι}


variable {N : Set (Multiset ι)}

theorem weighted_mono (ι : Type) [Fintype ι] {F H : ℕ → ℕ}
    (e : ∀ i, i ≤ k → F i ≤ H i) : weightedCount ι F k ≤ weightedCount ι H k :=
  Finset.sum_le_sum fun _ _ => e _ (Nat.sub_le _ _)

theorem weighted_strict (ι : Type) [Fintype ι] {F H : ℕ → ℕ}
    (e : ∀ i, i < k → F i ≤ H i) (l : F k < H k) :
    weightedCount ι F k < weightedCount ι H k := by
  unfold weightedCount
  apply Finset.sum_lt_sum
  · intro s _
    rcases (Nat.sub_le k s.val.card).lt_or_eq with t | t
    · exact e _ t
    rw [t]
    exact l.le
  refine ⟨⟨0,by simp⟩,Finset.mem_univ _,?_⟩
  simpa using l

variable [IsLocalRing B] [IsNoetherianRing B] [Fintype ι]
variable (W : Axes β ι)
include W

theorem Columns.bound (a : Columns w J N k)
    (u : ∀ i, i < k → counts N i = profile β J i) : counts N k ≤ profile β J k := by
  by_contra! h
  exact (weighted_strict ι (fun i t => (u i t).ge) h).not_ge (a.compare W).1

theorem Columns.minimum (a : Columns w J N k)
    (l : Window ι (counts N) k) (r : Realized ι (profile β J)) :
    AtLeast (profile β J) (counts N) := by
  obtain ⟨G,t,e⟩ := r
  rw [← e]
  apply l.prefix t
  intro d hd v
  rw [e] at v ⊢
  exact (a.truncate hd).bound W v

theorem Columns.restore (a : Columns w J N k) (d : ∀ i, i ≤ k → profile β J i ≤ counts N i)
    (u : g ∈ w.space J) (t : ∀ s : Positions N k, g s.val.val = 0) :
    Weight (maximalIdeal B) (k+1) g :=
  (a.compare W).2 (weighted_mono ι d) g u fun s => by rw [t]; exact Ideal.zero_mem _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
