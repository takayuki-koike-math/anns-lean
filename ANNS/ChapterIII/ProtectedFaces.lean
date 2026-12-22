module

public import ANNS.ChapterIII.PartialParents

/-! # Faces protected from all further subdivisions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Adaptive

open Nested CWBridge Descent

variable {T U : Triangulation X X} {x y : X} {s t r : Finset X} {G : Set (Set X)}
    {σ τ : Finset (Finset X)} {w z : Finset X → ℝ}


def Small (T : Triangulation X X) (G : Set (Set X)) (s : Finset X) : Prop :=
  ∃ O ∈ G, patch T s ⊆ O

def Safe (T : Triangulation X X) (G : Set (Set X)) : Set X :=
  {v | ∀ s ∈ T.complex.faces, v ∈ s → Small T G s}

def Fixed (T : Triangulation X X) (G : Set (Set X)) (s : Finset X) : Prop :=
  s ∈ T.complex.faces ∧ Guard (Safe T G) s

theorem Fixed.small (hs : Fixed T G s) : Small T G s := by
  obtain ⟨i,hi⟩ := (T.complex.isRelLowerSet_faces hs.1).1
  exact hs.2 i hi _ hs.1 hi

theorem Small.subset (h : Small T G s) (ht : patch U t ⊆ patch T s) : Small U G t := by
  obtain ⟨O,hO,he⟩ := h
  exact ⟨O,hO,ht.trans he⟩

theorem Small.inside (h : Small T G s) : patch T s ⊆ ⋃₀ G := by
  obtain ⟨O,hO,he⟩ := h
  exact he.trans (subset_sUnion_of_mem hO)

variable [Nonempty X]

def Refines (T U : Triangulation X X) (G : Set (Set X)) : Prop :=
  Anchored T ∧ Step T (Safe T G) U

theorem Refines.protected (h : Refines T U G) (hs : Guard (Safe T G) s) (hx : x ∈ patch T s) :
    (U.homeomorph x).val = (T.homeomorph x).val := by
  obtain ⟨σ,w,hg,hf,hw,he,hu⟩ := h.2 x
  have hl := sub_old hg hw he hx
  rw [hu,he]
  funext i
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨a,rfl⟩ := hg.atom _ ht (hs.mono (hl _ ht))
  rw [h.1.mark_vertex (hf _ ht)]
  by_cases h : a = i
  · simp [h,barycenter]
  simp [h,Ne.symm h,barycenter]

theorem Refines.safe (h : Refines T U G) (hs : s ∈ T.complex.faces)
    {i : X} (hi : i ∈ s) (hg : i ∈ Safe T G) : mark T s ∈ Safe U G := by
  intro r hr hv
  obtain ⟨t,ht,hle,hs'⟩ := h.2.eligible hs hr hv
  exact (hg t ht (hle hi)).subset hs'

theorem Refines.fixed (h : Refines T U G) (hs : Fixed T G s) : Fixed U G s := by
  obtain ⟨x,hx⟩ := exists_interior hs.1
  have he := h.protected hs.2 hx.1
  rw [← he] at hx
  refine ⟨hx.mem (U.homeomorph x).property,?_⟩
  intro i hi
  have hm := (T.complex.isRelLowerSet_faces hs.1).2
    (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty _)
  exact h.1.mark_vertex hm ▸ h.safe hm (Finset.mem_singleton_self i) (hs.2 _ hi)

theorem Refines.unsafe (h : Refines T U G) (hg : Flag (Safe T G) σ)
    (hf : ∀ t ∈ σ, t ∈ T.complex.faces)
    (hn : ¬ Guard (Safe U G) (σ.image (mark T))) :
    Chain σ ∧ ∀ s ∈ σ, ¬ Guard (Safe T G) s := by
  obtain ⟨v,hv,hv'⟩ := not_forall.mp hn |>.imp fun _ h => not_forall.mp h
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
  have he : ∀ s ∈ σ, ¬ Guard (Safe T G) s := by
    intro s hs hs'
    have ht' : ¬ Guard (Safe T G) t := by
      obtain ⟨a,ha⟩ := hg.ne _ ht
      exact fun e => hv' (h.safe (hf _ ht) ha (e _ ha))
    rcases hg.cmp _ hs _ ht with he|he|he
    · obtain ⟨i,hi⟩ := hg.ne _ hs
      exact hv' (h.safe (hf _ ht) (he hi) (hs' _ hi))
    · exact ht' (hs'.mono he)
    exact ht' he.2
  exact ⟨⟨hg.ne,fun s hs t ht => (hg.cmp _ hs _ ht).imp_right
    (fun a => a.resolve_right (fun e => he _ hs e.1))⟩,he⟩

end Adaptive
end ANNS.ChapterIII.Triangulations
