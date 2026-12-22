module

public import ANNS.ChapterIII.StableStages

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

/-!
An elementary lemma for concatenating finite strings of modifications.
The predicate P is required only at the checkpoints. In particular,
there is no noetherianity assumption on the whole space.
-/

namespace Schedule

variable {α : Type*} {E : α → α → Prop} {x y z : α} {n m : ℕ}

inductive Segment (E : α → α → Prop) : α → α → ℕ → Prop
  | nil (x : α) : Segment E x x 0
  | cons {x y z : α} {n : ℕ} (h : E x y) (t : Segment E y z n) : Segment E x z (n+1)

theorem Segment.join (p : Segment E x y n) (q : Segment E y z m) :
    Segment E x z (m+n) := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem Segment.zero (a : Segment E x y 0) : x = y := by
  cases a with
  | nil => rfl

theorem Segment.first (a : Segment E x y (n+1)) : ∃ z, E x z ∧ Segment E z y n := by
  cases a with
  | cons h t => exact ⟨_,h,t⟩

variable (E : ℕ → α → α → Prop) (P : ℕ → α → Prop)

/-- From a checkpoint, some finite number of elementary moves
suffice to reach the next checkpoint. -/
def Extend : Prop :=
  ∀ n x, P n x → ∃ y k, Segment (E n) x y k ∧ P (n+1) y

structure Cursor where
  rank : ℕ
  point : α
  left : ℕ
  pending : ∃ y, Segment (E rank) point y left ∧ P (rank+1) y

variable {E P}

theorem Extend.at_point (a : Extend E P) (h : P n x) :
    ∃ c : Cursor E P, c.rank = n ∧ c.point = x := by
  obtain ⟨y,k,t,p⟩ := a n x h
  exact ⟨⟨n,x,k,y,t,p⟩,rfl,rfl⟩

def Moves (c d : Cursor E P) : Prop :=
  E c.rank c.point d.point ∧
    ((d.rank = c.rank ∧ c.left = d.left + 1) ∨
      (d.rank = c.rank + 1 ∧ P d.rank d.point))

theorem Extend.advance (a : Extend E P) (r : ∀ n x, E n x x) (c : Cursor E P) :
    ∃ d, Moves c d := by
  obtain ⟨n,x,k,y,t,p⟩ := c
  cases k with
  | zero =>
    obtain rfl := t.zero
    obtain ⟨d,hd,e⟩ := a.at_point p
    exact ⟨d,show E n x d.point from e.symm ▸ r n x,
      Or.inr ⟨hd,by rw [hd,e]; exact p⟩⟩
  | succ k =>
    obtain ⟨z,h,u⟩ := t.first
    exact ⟨⟨n,z,k,y,u,p⟩,h,Or.inl ⟨rfl,rfl⟩⟩

end Schedule


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
