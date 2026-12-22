module

public import ANNS.ChapterIII.EllipticVariationSmooth

/-! # ANNS Exercise III.1. A partition on the full inverse image of a smaller neighborhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function Metric TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.EllipticVariation

open ComplexGeometry ComplexTangent ANNS
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

variable {u v : Pair} {t z : ℂ}

variable {x y w : Total} {p q : Torus} {a : H 2}

open AnalyticGeometry.Adjunction HolBundle HolBundle.Presentation
open scoped Manifold

attribute [local instance] charts

abbrev inverse (W : Opens base) : Opens Total :=
  Opens.comap (⟨project,continuous_fst⟩ : C(Total,↥base)) W

theorem choose_weights :
    ∃ W : Opens base,center ∈ W ∧ ∃ K : Set Total,IsCompact K ∧
      (inverse W : Set Total) ⊆ K ∧ ∃ P : Weights K,∀ i x,0 ≤ P.weight i x := by
  let := pure.real ∞
  let : LocallyCompactSpace Total := ChartedSpace.locallyCompactSpace (H 2) Total
  let : SigmaCompactSpace Total := sigmaCompactSpace_of_locallyCompact_secondCountable
  have h := proper.isCompact_preimage (isCompact_singleton (x:=center))
  obtain ⟨K,hk,hKi,_⟩ := exists_compact_between h isOpen_univ (subset_univ _)
  let W : Opens base := ⟨(project '' (interior K)ᶜ)ᶜ,
    (proper.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl⟩
  obtain ⟨P,hP⟩ := partition_nonnegative (E:=H 2) (U:=Windows) hk
    (fun i => (TX.data.U i).isOpen) (fun x _ => mem_iUnion.mpr ⟨x,coord_mem x⟩)
  refine ⟨W,?_,K,hk,?_,P,hP⟩
  · rintro ⟨x,hx,e⟩
    exact hx (hKi e)
  · intro x hx
    apply interior_subset
    exact by_contra fun h' => hx ⟨x,h',rfl⟩

end ANNS.ChapterIII.EllipticVariation
