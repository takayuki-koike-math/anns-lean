module

public import Oka.ConstructibleRestriction
public import Oka.FibreDimensionLocalRealization
public import Oka.AnalyticDimensionDrop

/-! For a pure map of irreducible analytic sets a proper subvariety cannot contain full fibres generically. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}

theorem thin (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (l : AnalyticSubset X.A L)
    (i : L ⊂ E) (u : PureDim X.A E (n+q)) (v : PureDim Y.A (f.base '' E) n) :
    jumpOn f L q ⊂ f.base '' E := by
  have j := (jump_subset f L q).trans (image_mono i.1)
  refine ⟨j,fun e => ?_⟩
  obtain ⟨y,t⟩ := r.1.image f.base
  obtain ⟨x,w,_,b⟩ := local_jump_realized l (proper_subset h l.closed i.1) (e t)
  have c := (add_le_add_left b 1).trans (AnalyticDimension.drop X.atlas a r l i x)
  rw [Set.Subset.antisymm j e,v y t,u x (i.1 w.1),← Nat.cast_add,
    ← Nat.cast_one (R := WithBot ℕ∞),← Nat.cast_add,Nat.cast_le] at c
  exact Nat.not_succ_le_self _ c

theorem outside (s : onSet f E q = E)
    {y : Y} (t : y ∈ f.base '' E) (k : y ∉ jumpOn f (E ∩ F) q) :
    y ∈ f.base '' (E \ F) := by
  by_contra b
  obtain ⟨x,hx,rfl⟩ := t
  have l : ∀ z ∈ E, f.base z = f.base x → z ∈ F :=
    fun z hz e => Classical.byContradiction fun w => b ⟨z,⟨hz,w⟩,e⟩
  have w : x ∈ onSet f E q := s.symm ▸ hx
  apply k
  refine ⟨x,⟨⟨hx,l x hx rfl⟩,w.2.trans (localDim_mono X.A ?_)⟩,rfl⟩
  exact Eventually.of_forall fun z e => ⟨⟨e.1,l z e.1 e.2⟩,e.2⟩

theorem open_part (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (t : AnalyticSubset X.A F) (i : ¬ E ⊆ F) :
    ∃ D : Set Y, AnalyticSubset Y.A D ∧ D ⊂ f.base '' E ∧
      (f.base '' E) \ D ⊆ f.base '' (E \ F) := by
  obtain ⟨n,q,u,v⟩ := dimensions a r h
  have l := AnalyticSets.inter a t
  have j : E ∩ F ⊂ E := ⟨inter_subset_left,fun e => i (e.trans inter_subset_right)⟩
  exact ⟨_,jumpOn_analytic f l (proper_subset h l.closed j.1) q,thin a r h l j u v,
    fun _ k => outside (all_lower a h u v.bounded) k.1 k.2⟩
end Oka.Grauert.AnalyticSpace.Constructible
