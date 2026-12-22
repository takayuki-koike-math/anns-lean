module

public import ANNS.ChapterIII.ExhaustionLevels

/-! # ANNS III.2.185. Normalized functions on a finite disjoint union -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {U W : Opens X} {Ω C : Set Y} {v : X → ℝ}

/-- A nonnegative function on the indicated set with the indicated zero locus.
    The values outside the open set are immaterial. -/
structure Profile (U : Opens X) (Z : Set X) (v : X → ℝ) : Prop where
  levels : Levels U v
  nonneg : ∀ x ∈ U, 0 ≤ v x
  zero : ∀ x ∈ U, v x = 0 ↔ x ∈ Z

variable {L : Set X} {V : L → Opens X} {s : L → X → ℝ}

theorem paste [Finite L] (e : ∀ i : L, i.val ∈ V i)
    (d : ∀ i j x, x ∈ V i → x ∈ V j → i = j)
    (h : ∀ i, Profile (V i) {(i : X)} (s i)) :
    ∃ f : X → ℝ, Profile (iSup V) L f ∧ ∀ i, EqOn (s i) f (V i) := by
  let f (x : X) := if u : ∃ i, x ∈ V i then s u.choose x else 0
  have a (i) : EqOn (s i) f (V i) := by
    intro x hx
    let u : ∃ i, x ∈ V i := ⟨i,hx⟩
    dsimp only [f]
    rw [dite_eq_left u,← d i _ x hx u.choose_spec]
  refine ⟨f,⟨?_,?_,?_⟩,a⟩
  · intro c
    have w : ((iSup V : Opens X) : Set X) ∩ {x | f x ≤ c} =
        ⋃ i, (V i : Set X) ∩ {x | s i x ≤ c} := by
      ext x
      constructor
      · rintro ⟨t,k⟩
        obtain ⟨i,i'⟩ := Opens.mem_iSup.mp t
        exact mem_iUnion.mpr ⟨i,i',le_of_eq_of_le (a i i') k⟩
      intro u
      obtain ⟨i,y,g⟩ := mem_iUnion.mp u
      exact ⟨le_iSup V i y,le_of_eq_of_le (a i y).symm g⟩
    rw [w]
    exact isCompact_iUnion fun i => (h i).levels c
  · intro x hx
    obtain ⟨i,t⟩ := Opens.mem_iSup.mp hx
    rw [← a i t]
    exact (h i).nonneg _ t
  · intro x hx
    constructor
    · obtain ⟨i,t⟩ := Opens.mem_iSup.mp hx
      rw [← a i t,(h i).zero _ t]
      exact fun r => (show x = i.val from r).symm ▸ i.property
    intro u
    let i : L := ⟨x,u⟩
    exact (a i (e i)).symm.trans (((h i).zero _ (e i)).mpr rfl)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
