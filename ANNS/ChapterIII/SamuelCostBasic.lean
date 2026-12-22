module

public import ANNS.ChapterIII.SamuelCostLayer

/-! # ANNS III.2.71–72. Total degree under an upper bound for each filtration step -/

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

theorem required_add (b t : ℕ) (h : ∀ i, i ≤ k → H i ≤ b) :
    required H k (b+t) = required H k b + (k+1)*t := by
  rw [required,required]
  have e (i : ℕ) (l : i ∈ Finset.range (k+1)) : b+t-H i = b-H i+t := by
    have := h _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp l))
    omega
  rw [Finset.sum_congr rfl e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    smul_eq_mul]

theorem required_mono (h : ∀ i, i ≤ k → H₁ i ≤ H i) (b : ℕ) :
    required H k b ≤ required H₁ k b :=
  Finset.sum_le_sum fun _ hi => Nat.sub_le_sub_left
    (h _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) _

theorem required_le [Fintype σ] (ν : σ → ℕ) (h : ∀ i, i ≤ k → below ν i ≤ H i) :
    required H k (Fintype.card σ) ≤ ∑ j, ν j := by
  refine (required_mono h _).trans ?_
  rw [layer_sum]
  exact Finset.sum_le_sum fun _ _ => min_le_right _ _

theorem required_eq [Fintype σ] (ν : σ → ℕ) (h : ∀ i, i ≤ k → below ν i = H i)
    (u : ∀ j, ν j ≤ k+1) :
    required H k (Fintype.card σ) = ∑ j, ν j := by
  have e : required H k (Fintype.card σ) =
      required (below ν) k (Fintype.card σ) :=
    Finset.sum_congr rfl fun i hi => by
      rw [h _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [e,layer_sum]
  exact Finset.sum_congr rfl fun j _ => min_eq_right (u j)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
