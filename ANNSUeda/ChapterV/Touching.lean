module

public import ANNSUeda.ChapterV.End

/-! # ANNS V.4.2. Compact neighborhoods supported on components meeting the center. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

variable {U K : Set X} {x : X}

/-- This weaker form of component control suffices for the maximum argument. -/
def Touching (Z K : Set X) : Prop :=
  ∀ S : Set X,IsClopen S → (K ∩ S).Nonempty → (Z ∩ S).Nonempty

theorem compact_touching [LocallyCompactSpace X] [T2Space X] [LocallyConnectedSpace X]
    (hc : IsCompact Z) (ho : IsOpen U) (hs : Z ⊆ U) :
    ∃ K : Set X,IsCompact K ∧ Z ⊆ interior K ∧ K ⊆ U ∧ Touching Z K := by
  obtain ⟨L,hL,hi,hu⟩ := exists_compact_between hc ho hs
  let W := ⋃ p : Z,connectedComponentIn (interior L) p.val
  have hw : IsOpen W := isOpen_iUnion fun _ => isOpen_interior.connectedComponentIn
  have hz : Z ⊆ W :=
    fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,mem_connectedComponentIn (hi hp)⟩
  have hsub : W ⊆ L :=
    iUnion_subset fun _ => (connectedComponentIn_subset _ _).trans interior_subset
  refine ⟨closure W,hL.closure_of_subset hsub,
    hz.trans (interior_maximal subset_closure hw),
    (closure_minimal hsub hL.isClosed).trans hu,?_⟩
  rintro S hS ⟨y,hy,hy'⟩
  obtain ⟨z,hz',hz''⟩ := mem_closure_iff.mp hy S hS.isOpen hy'
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz''
  have h := isPreconnected_connectedComponentIn.subset_isClopen hS ⟨z,hp,hz'⟩
  exact ⟨p.val,p.property,h (mem_connectedComponentIn (hi p.property))⟩

end
end ANNS.ChapterV
