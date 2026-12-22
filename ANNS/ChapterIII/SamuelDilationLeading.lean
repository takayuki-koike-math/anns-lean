module

public import ANNS.ChapterIII.SamuelDilationSource

/-! # ANNS III.2.71–72. Leading indices of the integral transformed columns -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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
variable {o : MonomialOrder ι}
variable {Z : Positions (w.diagram o I) k → A}
variable [IsLocalRing B]
variable {G : Positions (w.diagram o I) k → Multiset ι → B}
namespace Dilated
variable (a₀ : Dilated w β f I J ε o k Z G)
include a₀

theorem head (j : Positions (w.diagram o I) k) : HeadAt o (slot j) (G j) := by
  constructor
  · rw [a₀.delta j j,ite_eq_left rfl]
    exact isUnit_one
  intro s hs
  rcases (key_degree o hs).lt_or_eq with h|h
  · have l : 1 ≤ (slot j).card - s.card := by omega
    have t := Ideal.pow_le_pow_right l (a₀.weight j s)
    rwa [pow_one] at t
  rw [(a₀.div j).at_degree a₀.passage.lift.regular h]
  apply a₀.passage.map_max
  have t := a₀.base.square.same_residue a₀.base.entries j s
  exact (Submodule.sub_mem_iff_right _ ((a₀.base.leading j).2 s hs)).mp t

theorem head_shift (j : Positions (w.diagram o I) k) (t : Multiset ι) :
    HeadAt o (slot j + t) (push t (G j)) :=
  (a₀.head j).shift_by β t

theorem weight_shift (j : Positions (w.diagram o I) k) (t : Multiset ι) :
    Weight (maximalIdeal B) (slot j + t).card (push t (G j)) := by
  rw [Multiset.card_add]
  exact (a₀.weight j).shift_by t

theorem order_two (h : profile α I 1 = 0) (j : Positions (w.diagram o I) k) :
    2 ≤ (slot j).card := by
  by_contra e
  have q := (w.order_iff I 1).mp h (a₀.base.square.inside j)
  exact (a₀.base.leading j).1 (w.test.mp q _ (by omega))

end Dilated

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
