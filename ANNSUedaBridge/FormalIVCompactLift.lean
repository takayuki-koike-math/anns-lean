module

public import ANNSUedaBridge.FormalIVNeighbour
public import Oka.CompactSoftTopology

/-! # ANNS IV.2.14. A compact family admits one neighbourhood representative -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false


open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry
open Coherence QuotientCoherence

namespace Near
variable {R : LocRingSpC} {K L M : Set R.space} {U V W : Opens R.space} {x : R.space}

open Oka.Grauert.CompactSoft

def Local (f : Family R K) : Prop :=
  ∀ x ∈ K, ∃ (U : Opens R.space) (s : Ringed.Sections R.space U),
    x ∈ U ∧ ∀ y (hy : y ∈ K) (b : y ∈ U), f ⟨y,hy⟩ = germAt R b s

def Over (f : Family R K) (L : Set R.space) : Prop :=
  L ⊆ K → ∃ (U : Opens R.space) (i : L ⊆ (U : Set R.space))
    (s : Ringed.Sections R.space U), ∀ y (hy : y ∈ L) (b : y ∈ K),
      f ⟨y,b⟩ = germAt R (i hy) s

variable [T2Space R.space]

theorem join (f : Family R K) (l : IsCompact L) (m : IsCompact M)
    (a : Over f L) (b : Over f M) : Over f (L ∪ M) := by
  intro h
  have i : L ⊆ K := subset_union_left.trans h
  have j : M ⊆ K := subset_union_right.trans h
  obtain ⟨U,u,s,hs⟩ := a i
  obtain ⟨V,v,t,ht⟩ := b j
  obtain ⟨D,d,e⟩ := agree (s := s) (t := t) (K := L ∩ M) (inter_subset_left.trans u)
    (inter_subset_right.trans v) (fun y hy =>
      (hs y hy.1 (i hy.1)).symm.trans (ht y hy.2 (i hy.1)))
  obtain ⟨P,Q,p,q,k,r,g⟩ := shrink l m u v d
  obtain ⟨w,hp,hq⟩ := glue_pair (R.space.presheaf.map (homOfLE k).op s)
    (R.space.presheaf.map (homOfLE r).op t) (by
      intro y ha hb
      rw [germAt_res,germAt_res]
      exact e y (g ⟨ha,hb⟩) _ _)
  refine ⟨P ⊔ Q,union_subset_union p q,w,?_⟩
  rintro y (hy|hy) z
  · exact (hs y hy z).trans ((hp y (p hy)).trans (germAt_res k (p hy) s)).symm
  · exact (ht y hy z).trans ((hq y (q hy)).trans (germAt_res r (q hy) t)).symm

/-- This uses compactness only once, at a single fixed level. -/
theorem represented (k : IsCompact K) {f : Family R K} (h : Local f) :
    Represented f := by
  have v : Over f K := by
    refine patches k (Over f) (fun _ => ⟨⊥,empty_subset _,0,fun _ h => h.elim⟩)
      (fun _ _ => join f) ?_
    intro x hx
    obtain ⟨U,s,hx,eq⟩ := h x hx
    exact ⟨U,hx,fun _ _ i _ => ⟨U,i,s,fun y hy b => eq y b (i hy)⟩⟩
  obtain ⟨U,i,s,e⟩ := v Subset.rfl
  exact ⟨U,i,s,fun y hy => e y hy hy⟩

end Near

end ANNS.ChapterIV.SteinLimit
