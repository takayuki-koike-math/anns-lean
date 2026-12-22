module

public import ANNS.ChapterIII.SamuelTriFilter

/-! # ANNS III.2.71–72. Double counting pairs of derivative indices -/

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

/-- Counting pairs of monomials, with one distinguished member in the diagram. -/
def switchPair (N : Set (Multiset ι)) (k : ℕ) :
    (Σ t : Positions N k, Cut ι (k-t.val.val.card)) ≃
      (Σ s : Cut ι k, Positions N (k-s.val.card)) where
  toFun p := ⟨⟨p.2.val,p.2.property.trans (Nat.sub_le _ _)⟩,
    ⟨⟨p.1.val.val,by
      have h := p.2.property
      have u := p.1.val.property
      dsimp only
      omega⟩,p.1.property⟩⟩
  invFun p := ⟨⟨⟨p.2.val.val,p.2.val.property.trans (Nat.sub_le _ _)⟩,p.2.property⟩,
    ⟨p.1.val,by
      have h := p.2.val.property
      have u := p.1.property
      dsimp only
      omega⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Box (N : Set (Multiset ι)) (k : ℕ) :=
  (t : Positions N k) → Cut ι (k-t.val.val.card) → ℂ

theorem box_dimension [Fintype ι] (N : Set (Multiset ι)) (k : ℕ) :
    Module.finrank ℂ (Box N k) = weightedCount ι (counts N) k := by
  have e := Fintype.card_congr (switchPair N k)
  rw [Fintype.card_sigma,Fintype.card_sigma] at e
  rw [Module.finrank_pi_fintype]
  exact (Finset.sum_congr rfl (fun _ _ => Module.finrank_pi ℂ)).trans e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
