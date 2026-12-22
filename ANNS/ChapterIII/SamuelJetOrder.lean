module

public import ANNS.ChapterIII.SamuelJetFull

/-! # ANNS III.2.71–72. Recovering the order filtration from ranks -/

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

theorem zero_iff (I : Ideal A) (k : ℕ) :
    w.rows I k = ⊥ ↔ I ≤ maximalIdeal A ^ (k+1) := by
  constructor
  · intro h a ha
    apply (w.row_zero a).mp
    have t : w.row k a ∈ w.rows I k := ⟨a,ha,rfl⟩
    rwa [h,Submodule.mem_bot] at t
  intro h
  apply bot_unique
  rintro _ ⟨a,ha,rfl⟩
  exact (w.row_zero _).mpr (h ha)

include w

theorem order_iff (I : Ideal A) (k : ℕ) :
    profile α I k = 0 ↔ I ≤ maximalIdeal A ^ (k+1) := by
  rw [← w.rank,← w.zero_iff,Submodule.finrank_eq_zero]

theorem monotone (e : I ≤ P) (k : ℕ) : profile α I k ≤ profile α P k := by
  rw [← w.rank,← w.rank]
  exact Submodule.finrank_mono (show w.rows I k ≤ w.rows P k from
    fun _ h => image_mono (show (I : Set A) ⊆ P from e) h)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
