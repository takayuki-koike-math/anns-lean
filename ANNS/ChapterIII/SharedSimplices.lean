module

public import ANNS.ChapterIII.FaceStructure
public import ANNS.ChapterIII.AnalyticTriangulation

/-! # Describing compatible closed subsets by their open simplices -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


open CWBridge ChapterII.FaceNeighborhood ComplexGeometry.AnalyticGeometry

def Shared (T : Triangulation X ι) (x y : X) : Prop :=
  ∃ s, Carried (T.homeomorph x).val s ∧ Carried (T.homeomorph y).val s

structure OnFaces (T : Triangulation X ι) (S : Set X) : Prop where
  closed : IsClosed S
  shared : ∀ {x y}, Shared T x y → x ∈ S → y ∈ S

variable {T : Triangulation X ι} {S B : Set X} {J : Type}

theorem Shared.symm {x y : X} (h : Shared T x y) : Shared T y x := by
  obtain ⟨s,hx,hy⟩ := h
  exact ⟨s,hy,hx⟩

theorem OnFaces.adapted (h : OnFaces T S) : letI := complex T
    Adapted S := by
  let := complex T
  intro i
  rw [interior_eq T i]
  by_cases hd : Disjoint (stratum T i.2.val) S
  · exact Or.inr hd
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hd
  exact Or.inl (fun y hy => h.shared ⟨_,hx,hy⟩ hx')

theorem OnFaces.of_subcomplex (h : IsSubcomplex T S) : OnFaces T S := by
  refine ⟨h.closed T,?_⟩
  obtain ⟨K,_,hk⟩ := h
  rintro x y ⟨s,hx,hy⟩ hx'
  exact (hk y).mpr ⟨s,hx.mem ((hk x).mp hx'),hy.1⟩

theorem OnFaces.univ : OnFaces T univ :=
  ⟨isClosed_univ,fun _ _ => mem_univ _⟩

theorem OnFaces.empty : OnFaces T ∅ :=
  ⟨isClosed_empty,fun _ h => h.elim⟩

theorem OnFaces.union (hs : OnFaces T S) (hb : OnFaces T B) : OnFaces T (S ∪ B) :=
  ⟨hs.closed.union hb.closed,fun h => Or.imp (hs.shared h) (hb.shared h)⟩

theorem OnFaces.inter (hs : OnFaces T S) (hb : OnFaces T B) : OnFaces T (S ∩ B) :=
  ⟨hs.closed.inter hb.closed,fun h hx => ⟨hs.shared h hx.1,hb.shared h hx.2⟩⟩

theorem OnFaces.iInter {S : J → Set X} (h : ∀ j, OnFaces T (S j)) : OnFaces T (⋂ j, S j) :=
  ⟨isClosed_iInter (fun j => (h j).closed),fun he hx =>
    mem_iInter.mpr (fun j => (h j).shared he (mem_iInter.mp hx j))⟩

theorem OnFaces.iUnion [Finite J] {S : J → Set X} (h : ∀ j, OnFaces T (S j)) :
    OnFaces T (⋃ j, S j) := by
  refine ⟨isClosed_iUnion_of_finite (fun j => (h j).closed),?_⟩
  intro x y he hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨j,(h j).shared he hj⟩

theorem OnFaces.triangulates [T2Space X] (hs : OnFaces T S) {m : ℕ} {B : Fin m → Set X}
    (hb : ∀ j, OnFaces T (B j)) (he : ∀ j, B j ⊆ S) : Triangulates S B := by
  let := complex T
  exact ⟨complex T,inferInstance,structureOf T,compatible _ hs.closed hs.adapted
    (fun j => (hb j).closed) (fun j => (hb j).adapted) he⟩

end ANNS.ChapterIII.Triangulations
