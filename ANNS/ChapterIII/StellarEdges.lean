module

public import ANNS.ChapterIII.FaceCell
public import ANNS.ChapterIII.StellarMark

/-! # Cutting an edge without changing the old vertices

Two points are called adjacent here if one closed face contains both.
Subdivision refines this relation. The only possible new vertex is
the point inserted into the chosen edge.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Separate
open CWBridge

variable (T : Triangulation X ι) {x y z : X} {S : Set X}


def vertices := {x : X | ∃ i : ι, (T.homeomorph x).val ∈ closedFace {i}}

def Adj (x y : X) : Prop :=
  ∃ s ∈ T.complex.faces, x ∈ patch T s ∧ y ∈ patch T s

theorem unique {i : ι} (hx : (T.homeomorph x).val ∈ closedFace {i})
    (hy : (T.homeomorph y).val ∈ closedFace {i}) : x = y :=
  T.homeomorph.injective (Subtype.ext (single_unique hx hy))

theorem finite_vertices [CompactSpace X] : (vertices T).Finite := by
  let := T.finite_vertices
  let point := fun i : T.Vertex => T.homeomorph.symm
    ⟨_,{i.val},i.property,barycenter_mem _ (Finset.singleton_nonempty _)⟩
  refine (Set.finite_range point).subset ?_
  rintro x ⟨i,hi⟩
  let v : T.Vertex := ⟨i,(Carried.single hi).mem (T.homeomorph x).property⟩
  refine ⟨v,unique T ?_ hi⟩
  simp only [point,Homeomorph.apply_symm_apply]
  exact barycenter_mem _ (Finset.singleton_nonempty _)

theorem label_mem {i : ι} {s : Finset ι} (hx : (T.homeomorph x).val ∈ closedFace {i})
    (hy : x ∈ patch T s) : i ∈ s :=
  Finset.singleton_subset_iff.mp ((Carried.single hx).mono hy)

def insertAt {s : Finset ι} {p : X} (hp : Carried (T.homeomorph p).val s) :
    Triangulation X (Option ι) :=
  ⟨_,T.homeomorph.trans (Stellar.realizationEquiv T.complex hp),
    Stellar.locallyFinite hp T.locallyFinite⟩

variable {s : Finset ι} {p : X} (hp : Carried (T.homeomorph p).val s)

theorem refine_adj (h : Adj (insertAt T hp) x y) : Adj T x y := by
  obtain ⟨u,hu,hx,hy⟩ := h
  obtain ⟨t,ht,hut,hs⟩ := hu.2.2
  refine ⟨t,ht,?_,?_⟩
  · have h' := Stellar.collapses hp hx hut hs
    rwa [show ((insertAt T hp).homeomorph x).val =
      Stellar.lift hp (T.homeomorph x).val from rfl,Stellar.collapse_lift] at h'
  · have h' := Stellar.collapses hp hy hut hs
    rwa [show ((insertAt T hp).homeomorph y).val =
      Stellar.lift hp (T.homeomorph y).val from rfl,Stellar.collapse_lift] at h'

theorem new_vertex (hx : x ∈ vertices (insertAt T hp)) : x ∈ vertices T ∨ x = p := by
  obtain ⟨o,ho⟩ := hx
  change Stellar.lift hp (T.homeomorph x).val ∈ closedFace {o} at ho
  rcases o with _ | i
  · have e := single_unique ho (Stellar.lift_self hp)
    apply_fun Stellar.collapse (T.homeomorph p).val at e
    rw [Stellar.collapse_lift,Stellar.collapse_lift] at e
    exact Or.inr (T.homeomorph.injective (Subtype.ext e))
  · left
    have hz : Stellar.height hp (T.homeomorph x).val = 0 := ho.2.1 none (by simp)
    refine ⟨i,?_⟩
    obtain ⟨t,_,ht⟩ := (T.homeomorph x).property
    refine ⟨ht.1,?_,?_⟩
    · intro j hj
      simpa [Stellar.lift,hz] using ho.2.1 (some j) (by simpa using hj)
    · simpa [Stellar.lift,hz] using ho.2.2

theorem keep (hx : x ∈ vertices T) : x ∈ vertices (insertAt T hp) := by
  obtain ⟨i,hi⟩ := hx
  by_cases h : p = x
  · subst x
    exact ⟨none,Stellar.lift_self hp⟩
  exact ⟨some i,Stellar.lift_old hp hi (fun e => h (T.homeomorph.injective (Subtype.ext e)))⟩

end Separate
end ANNS.ChapterIII.Triangulations
