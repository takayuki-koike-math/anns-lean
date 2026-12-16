module

public import ANNS.ChapterII.SingularEdgeHomotopy
public import Mathlib.Topology.Homotopy.LocallyContractible

/-! # ANNS II.3.81. Local contractions suffice. The smaller neighborhood need not itself be contractible. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}

open SmallSingular
open scoped Topology

theorem locally_path_connected (h : LocallyContractibleSpace X) : LocallyPathConnectedSpace X where
  path_connected_basis x := by
    rw [Filter.hasBasis_self]
    intro s hs
    obtain ⟨v,hv,hx,y,⟨H⟩⟩ := h x s hs
    refine ⟨pathComponentIn s x, ?_, isPathConnected_pathComponentIn
      (mem_of_mem_nhds hs), pathComponentIn_subset⟩
    apply Filter.mem_of_superset hx
    intro z hz
    apply (joinedIn_iff_joined (mem_of_mem_nhds hs) (hv hz)).mpr
    exact ⟨(H.evalAt ⟨x,mem_of_mem_nhds hx⟩).trans (H.evalAt ⟨z,hz⟩).symm⟩

theorem patch_inclusion {S : Set X} (t : Fin (m+1) → ι) (hs : (meet U t : Set X) ⊆ S) :
    intersection (patches U) t ≤ inSubset X S := by
  intro a s he
  simp only [intersection,Subfunctor.iInf_obj,Set.mem_iInter] at he
  apply (mem_inSubset_iff X S a s).mpr
  exact fun y ↦ hs (fun i ↦ (mem_inSubset_iff X (sets U (t i)) a s).mp (he i) y)

def cut {S : Set X} (t : Fin (m+1) → ι) (hs : (meet U t : Set X) ⊆ S) :
    piece U t ⟶ singular S :=
  SSet.Subcomplex.homOfLE (patch_inclusion t hs) ≫ (subsetIso X S).inv

theorem cut_ι {S : Set X} (t : Fin (m+1) → ι) (hs : (meet U t : Set X) ⊆ S) :
    cut t hs ≫ TopCat.toSSet.map (subsetInclusion X S) = (intersection (patches U) t).ι := by
  rw [cut,← subsetIso_augmentation,Category.assoc,Iso.inv_hom_id_assoc]
  rfl

theorem cut_part {V : κ → Opens X} {S : Set X} (r : Refinement U V) (t : Fin (m+1) → κ)
    (hs : (meet V t : Set X) ⊆ S) (hi : S ⊆ meet U (r.index ∘ t)) :
    cut t hs ≫ TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hi)) ≫
      includePiece U (r.index ∘ t) = (refinement r).part t := by
  apply (cancel_mono (intersection (patches U) (r.index ∘ t)).ι).mp
  rw [Category.assoc,Category.assoc]
  exact cut_ι t hs

theorem component_primitive {V : κ → Opens X} {S : Set X} (r : Refinement U V)
    (t : Fin (m+1) → κ) (hs : (meet V t : Set X) ⊆ S) (hi : S ⊆ meet U (r.index ∘ t))
    (hn : (ContinuousMap.inclusion hi).Nullhomotopic)
    (a : Integral.SimplicialCochains.Cochain (piece U (r.index ∘ t)) G (p+1))
    (ha : Integral.SimplicialCochains.differential (piece U (r.index ∘ t)) G (p+1) a = 0) :
    ∃ b, Integral.SimplicialCochains.differential (piece V t) G p b =
      Integral.SimplicialCochains.pullback G ((refinement r).part t) (p+1) a := by
  let i := includePiece U (r.index ∘ t)
  let c := Integral.SimplicialCochains.pullback G i (p+1) a
  have hc : Integral.SimplicialCochains.differential
      (singular (meet U (r.index ∘ t))) G (p+1) c = 0 := by
    unfold c
    rw [← Integral.SimplicialCochains.pullback_differential, ha, map_zero]
  obtain ⟨b,hb⟩ := null_primitive (f := TopCat.ofHom (ContinuousMap.inclusion hi)) hn c hc
  refine ⟨Integral.SimplicialCochains.pullback G (cut t hs) p b,?_⟩
  rw [← Integral.SimplicialCochains.pullback_differential,hb,← cut_part r t hs hi]
  rfl

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
