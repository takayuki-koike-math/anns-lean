module

public import ANNS.ChapterII.CompactTraceShrink
public import Mathlib.Tactic

/-! # ANNS IV.2.27. Applying II.3.114 to all pairwise identities at once. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false



variable {X : Type} [TopologicalSpace X] {C : Set X}

open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
variable [T2Space X] {I : Type} [Finite I]

/-- The degree-one shrinking lemma II.3.114 in pointwise form. -/
theorem shrink_pairs (hc : IsCompact C) (U : I → Opens X) (hu : ∀ x ∈ C,∃ i,x ∈ U i)
    (P : I → I → X → Prop)
    (hp : ∀ i j x,x ∈ C → x ∈ U i → x ∈ U j → ∀ᶠ y in 𝓝 x,P i j y) :
    ∃ W : I → Opens X,(∀ x ∈ C,∃ i,x ∈ W i) ∧ (∀ i,W i ≤ U i) ∧
      ∀ i j x,x ∈ W i → x ∈ W j → P i j x := by
  let L (t : Fin (1+1) → I) : Opens X :=
    ⟨interior {x | P (t 0) (t 1) x},isOpen_interior⟩
  have hU : C ⊆ (iSup U : Opens X) := fun x hx => Opens.mem_iSup.mpr (hu x hx)
  obtain ⟨W,hW,hsub,he⟩ := Trace.shrink (X := TopCat.of X) (n := 1) hc U hU L
    (fun t x hx => mem_interior_iff_mem_nhds.mpr (hp _ _ _ x.property (hx 0) (hx 1)))
  refine ⟨W,fun _ h => Opens.mem_iSup.mp (hW h),hsub,?_⟩
  intro i j x hi hj
  have hm : x ∈ meet (X := TopCat.of X) W ![i,j] := by
    intro k
    fin_cases k
    · exact hi
    · exact hj
  exact interior_subset (he ![i,j] hm)

end
end ANNS.ChapterIV.JetTopology
