module

public import ANNS.ChapterIII.SamuelTriWeight

/-! # ANNS III.2.71–72. A finite space of measurements on transported jets -/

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

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B}
variable {w : Transport β ι}
variable {L : List ι}

variable [IsLocalRing B] [IsNoetherianRing B] [Fintype ι]
variable (W : Axes β ι)

/-- The space in which to record the image jets. -/
abbrev Samples (J : Ideal B) (k : ℕ) :=
  (s : Cut ι k) → ↥(W.rows J (k-s.val.card))

def weightedCount (ι : Type) [Fintype ι] (H : ℕ → ℕ) (k : ℕ) :=
  ∑ s : Cut ι k, H (k-s.val.card)

theorem sample_dimension (J : Ideal B) (k : ℕ) :
    Module.finrank ℂ (Samples W J k) = weightedCount ι (profile β J) k := by
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun _ _ => W.rank _ _

namespace Transport

def observe (k : ℕ) (g : w.space J) : Samples W J k :=
  fun s => ⟨W.row _ (w.probe g.val s.val),_,Transport.read_mem g.property s.val.toList,rfl⟩

theorem observe_add (k : ℕ) (a b : w.space J) :
    observe W k (a+b) = observe W k a + observe W k b := by
  funext s
  apply Subtype.ext
  exact (congrArg (W.row _) (w.read_add s.val.toList a.val b.val)).trans (W.row_add _ _ _)

theorem observe_const (k : ℕ) (z : ℂ) (a : w.space J) :
    observe W k (β z • a) = z • observe W k a := by
  funext s
  apply Subtype.ext
  exact (congrArg (W.row _) (w.read_const s.val.toList z a.val)).trans (W.row_scale _ _ _)

theorem observe_zero (k : ℕ) (a : w.space J) :
    observe W k a = 0 ↔ Weight (maximalIdeal B) (k+1) a.val := by
  rw [w.probes,funext_iff]
  constructor
  · intro h s
    exact (W.row_zero _).mp (congrArg Subtype.val (h s))
  intro h s
  exact Subtype.ext ((W.row_zero _).mpr (h s))

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
