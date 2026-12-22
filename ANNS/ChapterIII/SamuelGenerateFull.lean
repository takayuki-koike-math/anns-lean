module

public import ANNS.ChapterIII.SamuelRecoverBase

/-! # ANNS III.2.71–72. A frame generating all truncated columns over the local ring -/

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

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable {w : Axes α ι} {p : σ → Multiset ι} {z : σ → A}
variable {τ : Type} {z₀ : Cut ι k → A}

namespace Axes

def column (w : Axes α ι) (k : ℕ) (a : A) (i : Cut ι k) := w.op i.val a

theorem column_sum [Fintype σ] (w : Axes α ι) (k : ℕ) (z : σ → A) :
    w.column k (∑ j, z j) = ∑ j, w.column k (z j) := by
  funext i
  rw [Finset.sum_apply]
  unfold column
  exact map_sum (AddMonoidHom.mk' (w.op i.val) (w.add i.val)) z _

theorem full_table (w : Axes α ι) (k : ℕ) :
    ∃ z₀ : Cut ι k → A, IsUnit (w.table Subtype.val z₀).det := by
  choose z₀ _ h using fun t : Cut ι k => w.mem_rows.mp (w.point_row t 1)
  exact ⟨z₀,w.table_unit _ _ fun i j => congrFun (h j) i⟩

theorem coefficients (e : IsUnit (w.table Subtype.val z₀).det) (b : A) :
    ∃ c : Cut ι k → A, ∀ s : Multiset ι, s.card ≤ k →
      w.op s b = ∑ j, c j * w.op s (z₀ j) := by
  let M := w.table Subtype.val z₀
  let u := w.column k b
  let c := (M⁻¹).mulVec u
  have h : M.mulVec c = u := by
    rw [show c = (M⁻¹).mulVec u from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M e,Matrix.one_mulVec]
  refine ⟨c,fun s l => ?_⟩
  have t := congrFun h ⟨s,l⟩
  change (∑ j, w.op s (z₀ j) * c j) = w.op s b at t
  rw [← t]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
