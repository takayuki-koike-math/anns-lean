module

public import ANNS.ChapterIII.StablePath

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

namespace Schedule

variable {α : Type*} {E : ℕ → α → α → Prop} {P : ℕ → α → Prop}
    {c : ℕ → Cursor E P}

theorem mono (h : ∀ j, Moves (c j) (c (j+1))) :
    Monotone (fun j => (c j).rank) := by
  apply monotone_nat_of_le_succ
  intro j
  change (c j).rank ≤ (c (j+1)).rank
  rcases (h j).2 with t | t
  · exact t.1.ge
  rw [t.1]
  exact Nat.le_succ _

/-- Each pending segment ends in finitely many steps. -/
theorem later (h : ∀ j, Moves (c j) (c (j+1))) (i : ℕ) :
    ∃ j > i, (c j).rank = (c i).rank + 1 ∧ P (c j).rank (c j).point := by
  generalize he : (c i).left = k
  induction k generalizing i with
  | zero =>
    rcases (h i).2 with t | t
    · omega
    exact ⟨i+1,Nat.lt_succ_self _,t⟩
  | succ k ih =>
    rcases (h i).2 with t | t
    · obtain ⟨j,hj,hk,hp⟩ := ih (i+1) (by omega)
      exact ⟨j,by omega,hk.trans (congrArg Nat.succ t.1),hp⟩
    exact ⟨i+1,Nat.lt_succ_self _,t⟩

theorem visit (h : ∀ j, Moves (c j) (c (j+1))) (r : (c 0).rank = 0)
    (p : P 0 (c 0).point) (n : ℕ) : ∃ j ≥ n, (c j).rank = n ∧ P n (c j).point := by
  induction n with
  | zero => exact ⟨0,le_rfl,r,p⟩
  | succ k ih =>
    obtain ⟨i,hi,hr,_⟩ := ih
    obtain ⟨j,hj,hg,hp⟩ := later h i
    rw [hr] at hg
    exact ⟨j,by omega,hg,hg ▸ hp⟩

theorem schedule (a : Extend E P) (r : ∀ n x, E n x x) {x : α} (p : P 0 x) :
    ∃ (u : ℕ → α) (k : ℕ → ℕ), u 0 = x ∧ Monotone k ∧
      (∀ j, E (k j) (u j) (u (j+1))) ∧
      ∀ n, ∃ j ≥ n, k j = n ∧ P n (u j) := by
  obtain ⟨c,hc,e⟩ := a.at_point p
  choose next hn using a.advance r
  let f : ℕ → Cursor E P := Nat.rec c (fun _ t => next t)
  have h : ∀ j, Moves (f j) (f (j+1)) := fun j => hn (f j)
  have h₀ : P 0 (f 0).point := by
    change P 0 c.point
    rw [e]
    exact p
  exact ⟨fun j => (f j).point,fun j => (f j).rank,e,mono h,fun j => (h j).1,
    visit h hc h₀⟩

end Schedule


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
