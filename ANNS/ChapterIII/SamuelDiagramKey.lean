module

public import ANNS.ChapterIII.SamuelJetOrder

/-! # ANNS III.2.71–72. Ordering mixed partials by degree and monomial order -/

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
variable (o : MonomialOrder ι)

def key (s : Multiset ι) : ℕ ×ₗ o.syn :=
  toLex (s.card,o.toSyn (Multiset.toFinsupp s))

theorem key_inj : Function.Injective (key o) := by
  intro s t e
  have h := congrArg (fun z : ℕ ×ₗ o.syn => (ofLex z).2) e
  exact Multiset.toFinsupp.injective (o.toSyn.injective h)

theorem key_lt :
    key o s < key o t ↔ s.card < t.card ∨
      (s.card = t.card ∧ o.toSyn (Multiset.toFinsupp s) < o.toSyn (Multiset.toFinsupp t)) := by
  rw [key,key,Prod.Lex.lt_iff]
  rfl

theorem key_shift (u : Multiset ι) :
    key o (s+u) < key o (t+u) ↔ key o s < key o t := by
  rw [key_lt,key_lt,Multiset.card_add,Multiset.card_add,Nat.add_lt_add_iff_right,
    Nat.add_right_cancel_iff,map_add,map_add,map_add,map_add,add_lt_add_iff_right]

theorem key_cons (i : ι) :
    key o (i ::ₘ s) < key o (i ::ₘ t) ↔ key o s < key o t := by
  rw [← Multiset.singleton_add,← Multiset.singleton_add,add_comm _ s,add_comm _ t,key_shift]

theorem key_degree (h : key o s < key o t) : s.card ≤ t.card := by
  rcases (key_lt o).mp h with e|⟨e,_⟩
  · exact e.le
  exact e.le

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
