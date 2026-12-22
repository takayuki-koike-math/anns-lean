module

public import ANNS.ChapterIII.SamuelDivideCompare

/-! # ANNS III.2.71–72. Multilinear expansion in individual rows and columns -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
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

variable {L J : Ideal B} {b c ε : B}

variable {τ : Type} [Fintype σ] [DecidableEq σ] {p : σ → Multiset ι}
variable {G : σ → Multiset ι → B}

theorem sum_rows [Fintype τ] (g : σ → τ → σ → B) :
    (Matrix.of (fun i => ∑ j, g i j)).det =
      ∑ q : σ → τ, (Matrix.of fun i => g i (q i)).det :=
  Matrix.detRowAlternating.toMultilinearMap.map_sum g

theorem sum_columns [Fintype τ] (g : σ → τ → σ → B) :
    (Matrix.of (fun i j => ∑ l, g j l i)).det =
      ∑ q : σ → τ, (Matrix.of fun i j => g j (q j) i).det := by
  have e : (Matrix.of (fun i j => ∑ l, g j l i)) =
      (Matrix.of (fun i => ∑ j, g i j)).transpose := by
    ext i j
    simp [Finset.sum_apply]
  rw [e,Matrix.det_transpose,sum_rows]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (Matrix.det_transpose (Matrix.of fun i => g i (q i))).symm

def array (p : σ → Multiset ι) (G : σ → Multiset ι → B) : Matrix σ σ B :=
  Matrix.of fun i j => G j (p i)

theorem array_sum [Fintype τ] (p : σ → Multiset ι) (g : σ → τ → Multiset ι → B) :
    (array p (fun i => ∑ j, g i j)).det =
      ∑ q : σ → τ, (array p fun i => g i (q i)).det := by
  have e : array p (fun i => ∑ j, g i j) =
      Matrix.of (fun i j => ∑ l, g j l (p i)) := by
    ext
    simp [array,Finset.sum_apply]
  rw [e]
  exact sum_columns (fun i l j => g i l (p j))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
