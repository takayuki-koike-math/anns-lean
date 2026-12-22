module

public import ANNS.ChapterIII.SamuelJetProfile

/-! # ANNS III.2.71–72. The dimension of the ambient jet algebra -/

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

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable (w : Axes α ι)

namespace Axes

theorem diagonal_value (s t : Multiset ι) :
    w.entry s (w.monomial t) = 0 ↔ s ≠ t := by
  rw [entry_zero,diagonal]

theorem point_row (t : Cut ι k) (z : ℂ) :
    (fun s => if s = t then z else 0) ∈ w.rows ⊤ k := by
  let u := w.monomial t.val
  have e : w.entry t.val u ≠ 0 := fun h => (w.diagonal_value _ _).mp h rfl
  refine ⟨α (z / w.entry t.val u) * u,trivial,?_⟩
  rw [w.row_scale]
  funext s
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases h : s = t
  · subst s
    rw [ite_eq_left rfl]
    exact div_mul_cancel₀ _ e
  rw [ite_eq_right h,show w.row k u s = 0 from
    (w.diagonal_value _ _).mpr (fun b => h (Subtype.ext b)),mul_zero]

theorem rows_top (k : ℕ) : w.rows ⊤ k = ⊤ := by
  apply top_unique
  intro b _
  have e : b = ∑ t : Cut ι k, fun s => if s = t then b t else 0 := by
    funext s
    simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun t _ => w.point_row t _

include w

theorem bound (I : Ideal A) (k : ℕ) : profile α I k ≤ Fintype.card (Cut ι k) := by
  rw [← w.rank,← Module.finrank_pi ℂ]
  exact Submodule.finrank_le _

theorem full (k : ℕ) : profile α ⊤ k = Fintype.card (Cut ι k) := by
  rw [← w.rank,w.rows_top,finrank_top,Module.finrank_pi]

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
