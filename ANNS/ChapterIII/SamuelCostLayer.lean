module

public import ANNS.ChapterIII.SamuelBoxRestore

/-! # ANNS III.2.71–72. Weights of minors by counting missing jet ranks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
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

/-- Minimum total degree required of b independent columns through order k,
with all unfilled slots assigned degree k+1. -/
def required (H : ℕ → ℕ) (k b : ℕ) := ∑ i ∈ Finset.range (k+1), (b - H i)

def below [Fintype σ] (ν : σ → ℕ) (i : ℕ) := Fintype.card {j // ν j ≤ i}

theorem layer_count (n k : ℕ) :
    (∑ i ∈ Finset.range (k+1), if i < n then 1 else 0) = min (k+1) n := by
  have h : (Finset.range (k+1)).filter (fun i => i < n) = Finset.range (min (k+1) n) := by
    ext i
    simp [lt_min_iff]
  rw [Finset.sum_boole,h,Finset.card_range,Nat.cast_id]

theorem layer_tail [Fintype σ] (ν : σ → ℕ) (i : ℕ) :
    (∑ j, if i < ν j then 1 else 0) = Fintype.card σ - below ν i := by
  rw [below,Finset.sum_boole,Nat.cast_id,
    ← Fintype.card_subtype_compl, Fintype.card_subtype]
  simp only [not_le]

theorem layer_sum [Fintype σ] (ν : σ → ℕ) (k : ℕ) :
    required (below ν) k (Fintype.card σ) = ∑ j, min (k+1) (ν j) := by
  unfold required
  simp_rw [← layer_tail]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => layer_count _ _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
