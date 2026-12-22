module

public import ANNS.ChapterIII.SamuelGenerateIdeal

/-! # ANNS III.2.71–72. Reindexing arbitrary minors and bounding their size -/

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

variable [Fintype σ] [DecidableEq σ]

theorem minor_mem (hp : ∀ i, (p i).card ≤ k) (hz : ∀ j, z j ∈ I) (l : grade p ≤ r) :
    (w.table p z).det ∈ w.minors I k (Fintype.card σ) r := by
  let e := (Fintype.equivFin σ).symm
  let q : Picks ι k (Fintype.card σ) r :=
    ⟨fun i => ⟨p (e i),hp _⟩,by
      exact (Equiv.sum_comp e (fun i => (p i).card)).le.trans l⟩
  rw [← Matrix.det_submatrix_equiv_self e (w.table p z)]
  exact minors_le.mp le_rfl q (z ∘ e) (fun i => hz _)

theorem distinct (a₀ : (w.table p z).det ≠ 0) : Function.Injective p := by
  intro i j h
  by_contra e
  apply a₀
  exact Matrix.det_zero_of_row_eq e (by funext l; simp [table,h])

theorem minor_size (hp : ∀ i, (p i).card ≤ k) (a₀ : (w.table p z).det ≠ 0) :
    Fintype.card σ ≤ Fintype.card (Cut ι k) :=
  Fintype.card_le_of_injective (fun i => (⟨p i,hp i⟩ : Cut ι k))
    fun _ _ h => distinct a₀ (congrArg Subtype.val h)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
