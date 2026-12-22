module

public import ANNS.ChapterIII.StellarCut

/-! # Disjoint closed stars around finitely many prescribed vertices

First cut all edges between marked points. Now the midpoint inserted in an
edge from a marked point cannot be adjacent to a different marked point.
It therefore suffices to cut the finitely many remaining old edges from
the marked points. In particular no two marked vertices share a neighbor.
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


def Independent (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Adj T x y → x = y

def Shared (S : Set X) (z : X) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Adj T x z ∧ Adj T y z

theorem prune (hs : S ⊆ vertices T) {E : Set (X × X)} (hf : E.Finite)
    (he : E ⊆ S ×ˢ vertices T) :
    ∃ κ : Type, ∃ U : Triangulation X κ, vertices T ⊆ vertices U ∧
      (∀ x y, Adj U x y → Adj T x y) ∧
      (∀ x y, (x,y) ∈ E → Adj U x y → x = y) ∧
      (Independent T S → ∀ z ∈ vertices U, Shared U S z → z ∈ vertices T) := by
  induction E,hf using Set.Finite.induction_on with
  | empty => exact ⟨ι,T,Subset.rfl,fun _ _ h => h,fun _ _ h => h.elim,fun _ _ h _ => h⟩
  | @insert p E _ _ ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨κ,U,hu,hf,hc,hb⟩ := ih ((subset_insert _ _).trans he)
    by_cases h : x = y
    · refine ⟨κ,U,hu,hf,?_,hb⟩
      rintro a b (e | he') hab
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact h
      · exact hc a b he' hab
    have hxy := he (mem_insert _ _)
    obtain ⟨η,V,hv,hg,hk,hn⟩ := cut U (hu (hs hxy.1)) (hu hxy.2) h
    refine ⟨η,V,hu.trans hv,fun a b e => hf a b (hg a b e),?_,?_⟩
    · rintro a b (e | he') hab
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact (hk hab).elim
      · exact hc a b he' (hg _ _ hab)
    · rintro hi z hz ⟨a,ha,b,hb',hne,ha',hb''⟩
      by_cases hz' : z ∈ vertices U
      · exact hb hi z hz' ⟨a,ha,b,hb',hne,hg _ _ ha',hg _ _ hb''⟩
      have step := hn z hz hz'
      exact (hne ((hi a ha x hxy.1 (hf _ _ (step _ ha'))).trans
        (hi b hb' x hxy.1 (hf _ _ (step _ hb''))).symm)).elim

theorem separate [CompactSpace X] (ht : Triangulable X) (hf : S.Finite) :
    ∃ ι : Type, ∃ T : Triangulation X ι, S ⊆ vertices T ∧
      ∀ z ∈ vertices T, ¬ Shared T S z := by
  obtain ⟨ι,T,hT⟩ := mark_points ht hf
  have hs : S ⊆ vertices T := fun _ => hT _
  obtain ⟨κ,U,hu,_,hc,_⟩ := prune T hs (hf.prod hf) (Set.prod_mono Subset.rfl hs)
  have hi : Independent U S := fun x hx y hy => hc x y ⟨hx,hy⟩
  obtain ⟨η,V,hv,_,hc',hb⟩ :=
    prune U (hs.trans hu) (hf.prod (finite_vertices U)) Subset.rfl
  refine ⟨η,V,(hs.trans hu).trans hv,?_⟩
  intro z hz h
  have hz' := hb hi z hz h
  obtain ⟨x,hx,y,hy,hne,hx',hy'⟩ := h
  exact hne ((hc' _ _ ⟨hx,hz'⟩ hx').trans (hc' _ _ ⟨hy,hz'⟩ hy').symm)

end Separate
end ANNS.ChapterIII.Triangulations
