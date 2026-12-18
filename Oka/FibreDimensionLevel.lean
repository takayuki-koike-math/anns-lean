module

public import Oka.FibreDimensionCompactImage

/-! Restricting the target commutes with the jump loci, and maximal fibres force constant components. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem jump_inter (f : X ⟶ Y) (E : Set X) (D : Set Y) (q : ℕ) :
    jumpOn f (E ∩ f.base ⁻¹' D) q = jumpOn f E q ∩ D := by
  have e (x : X) (hx : f.base x ∈ D) :
      E ∩ f.base ⁻¹' D ∩ fibreSet f x = E ∩ fibreSet f x := by
    refine Subset.antisymm ?_ ?_
    · exact fun _ u => ⟨u.1.1,u.2⟩
    · exact fun z u => ⟨⟨u.1,show f.base z ∈ D from (show f.base z = f.base x from u.2).symm ▸ hx⟩,u.2⟩
  ext y
  constructor
  · rintro ⟨x,⟨⟨hx,t⟩,h⟩,rfl⟩
    rw [e x t] at h
    exact ⟨⟨x,⟨hx,h⟩,rfl⟩,t⟩
  rintro ⟨⟨x,⟨hx,h⟩,rfl⟩,t⟩
  exact ⟨x,⟨⟨hx,t⟩,by rw [e x t]; exact h⟩,rfl⟩

theorem constant_of_maximal (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (b : Bounded X.A E q) (w : x ∈ onSet f E q) :
    ∀ z ∈ E, f.base z = f.base x := by
  intro z hz
  by_contra l
  have s : E ∩ fibreSet f x ⊂ E := ⟨inter_subset_left,fun t => l (t hz).2⟩
  have u := (drop X.atlas a r (AnalyticSets.inter a (analytic_set f x)) s x).trans (b x w.1)
  have v := (add_le_add_left w.2 1).trans u
  rw [← Nat.cast_one,← Nat.cast_add,Nat.cast_le] at v
  exact Nat.not_succ_le_self _ v

theorem constant_jump (f : X ⟶ Y) (c : ∀ x ∈ E, f.base x = y) (q n : ℕ) :
    Bounded Y.A (jumpOn f E q) n := by
  apply singleton_bound Y.atlas
  rintro _ ⟨u,h,rfl⟩ _ ⟨v,t,rfl⟩
  exact (c u h.1).trans (c v t.1).symm
end Oka.Grauert.AnalyticSpace.FibreDimension
