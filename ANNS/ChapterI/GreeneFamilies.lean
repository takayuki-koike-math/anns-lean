module

public import ANNS.ChapterI.GreeneMaximalParts

/-! # Each colour gives a nested family of filled compact components
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}

namespace RoomCover
variable {n : ℕ} [ChartedSpace (Chart n) M] (C : RoomCover n M)
variable (u : C.Index → ℝ)

variable {F : C.Label u → Set M} {S : C.Label u → Set (Set M)}


def family (S : C.Label u → Set (Set M)) (j : Fin (n+1)) : Set (Set M) :=
  {D | ∃ b : C.Label u,C.colour u b = j ∧ ∃ L ∈ S b,fill L = D}

theorem core_disjoint (h : ∀ b,Pieces (F b) (C.piece u b) (S b)) (a b : C.Label u)
    (he : C.colour u a = C.colour u b) (hk : K ∈ S a) (hl : L ∈ S b) :
    K = L ∨ Disjoint K L := by
  by_cases e : a = b
  · subst b
    exact (h a).disjoint K hk L hl
  exact Or.inr ((C.separate u _ _ he e).mono ((h a).good _ hk).2.2 ((h b).good _ hl).2.2)

variable [T2Space M] [LocallyPathConnectedSpace M] [PreconnectedSpace M] [NoncompactSpace M]

omit [NoncompactSpace M] in
theorem family_nested (h : ∀ b,Pieces (F b) (C.piece u b) (S b)) (j : Fin (n+1)) :
    ∀ K ∈ C.family u S j,∀ L ∈ C.family u S j,Disjoint K L ∨ K ⊆ L ∨ L ⊆ K := by
  rintro _ ⟨a,ha,K,hK,rfl⟩ _ ⟨b,hb,L,hL,rfl⟩
  rcases C.core_disjoint u h a b (ha.trans hb.symm) hK hL with rfl|he
  · exact Or.inr (Or.inl Subset.rfl)
  exact nested ((h b).good _ hL).1.isClosed ((h a).good _ hK).2.1 ((h b).good _ hL).2.1 he

theorem admissible (h : ∀ b,Pieces (F b) (C.piece u b) (S b)) (j : Fin (n+1)) :
    Admissible (C.family u S j) := by
  have hm (b) (D) (hd : D ∈ S b) :=
    (C.room (C.pivot u b)).filled ((h b).good D hd).2.1 ((h b).good D hd).1
      (((h b).good D hd).2.2.trans (C.subdomain u b))
  constructor
  · rintro _ ⟨b,_,D,hd,rfl⟩
    exact (hm b D hd).2.1
  · rintro _ ⟨b,_,D,hd,rfl⟩
    exact fill_connected ((h b).good _ hd).1.isClosed ((h b).good _ hd).2.1
  · rintro _ ⟨b,_,D,hd,rfl⟩
    exact (hm b D hd).2.2
  · intro K hk
    refine ((C.finiteness u hk).biUnion (fun b _ ↦ (h b).finite.image fill)).subset ?_
    rintro _ ⟨⟨b,_,D,hd,rfl⟩,x,hx,hxk⟩
    exact mem_iUnion₂.mpr ⟨b,⟨x,(hm b D hd).1 hx,hxk⟩,D,hd,rfl⟩

end RoomCover

end ANNS.GreeneWu
