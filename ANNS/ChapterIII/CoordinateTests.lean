module

public import ANNS.ChapterIII.CoordinateLoci

/-! # Building subcomplexes from coordinate equalities and closed conditions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


variable {J L : Type} {A : L → Set X}
    {B C : Set (J → X)}

namespace CoordinateLocus

theorem top : CoordinateLocus A (univ : Set (J → X)) :=
  ⟨isClosed_univ,fun _ _ _ => mem_univ _⟩

theorem bot : CoordinateLocus A (∅ : Set (J → X)) :=
  ⟨isClosed_empty,fun _ _ h => h.elim⟩

theorem diagonal [T2Space X] (i j : J) :
    CoordinateLocus A {x : J → X | x i = x j} :=
  ⟨isClosed_eq (continuous_apply i) (continuous_apply j),fun h _ => (h i j).mp⟩

theorem member (i : J) (l : L) (h : IsClosed (A l)) :
    CoordinateLocus A {x : J → X | x i ∈ A l} :=
  ⟨h.preimage (continuous_apply i),fun _ h => (h i l).mp⟩

theorem union (hb : CoordinateLocus A B) (hc : CoordinateLocus A C) :
    CoordinateLocus A (B ∪ C) :=
  ⟨hb.closed.union hc.closed,fun d h => Or.imp (hb.tests d h) (hc.tests d h)⟩

theorem inter (hb : CoordinateLocus A B) (hc : CoordinateLocus A C) :
    CoordinateLocus A (B ∩ C) :=
  ⟨hb.closed.inter hc.closed,fun d h t => ⟨hb.tests d h t.1,hc.tests d h t.2⟩⟩

theorem iInter {M : Type} {Z : M → Set (J → X)} (h : ∀ j, CoordinateLocus A (Z j)) :
    CoordinateLocus A (⋂ j, Z j) :=
  ⟨isClosed_iInter (fun j => (h j).closed),fun d t b =>
    mem_iInter.mpr (fun j => (h j).tests d t (mem_iInter.mp b j))⟩

theorem iUnion {M : Type} [Finite M] {Z : M → Set (J → X)}
    (h : ∀ j, CoordinateLocus A (Z j)) : CoordinateLocus A (⋃ j, Z j) := by
  refine ⟨isClosed_iUnion_of_finite (fun j => (h j).closed),?_⟩
  intro x y hd ht hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨j,(h j).tests hd ht hj⟩

theorem fat_diagonal [Finite J] [T2Space X] :
    CoordinateLocus A {x : J → X | ¬ Injective x} := by
  let M := {p : J × J // p.1 ≠ p.2}
  have he : {x : J → X | ¬ Injective x} =
      ⋃ p : M, {x | x p.val.1 = x p.val.2} := by
    ext x
    constructor
    · intro hn
      obtain ⟨i,j,hij,hne⟩ := not_injective_iff.mp hn
      exact mem_iUnion.mpr ⟨⟨(i,j),hne⟩,hij⟩
    intro h
    obtain ⟨p,hp⟩ := mem_iUnion.mp h
    exact fun he => p.property (he hp)
  rw [he]
  exact iUnion (fun _ => diagonal _ _)

end CoordinateLocus
end ANNS.ChapterIII.Triangulations
