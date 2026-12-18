module

public import ANNS.ChapterIII.ExtendedOperations
public import ANNS.ChapterIII.RegularComponentsTest
public import ANNS.ChapterIII.ConnectedComplement

/-! # ANNS III.2.71. Equivalence of nonzero on every component and nowhere dense support. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open Components

/-- The ideal sheaf is not identically zero on any connected component, including
zero-dimensional components. -/
def NonzeroOnComponents (I : DefiningIdeal R) : Prop :=
  ∀ p : R.space, ∃ q ∈ connectedComponent p, I.atPoint q ≠ ⊥

theorem component_open (h : IsComplexManifold R) (p : R.space) :
    IsOpen (connectedComponent p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  rw [connectedComponent_eq hq]
  exact Principal.component_mem h q

theorem nonzero_of_dense (h : IsComplexManifold R) (hd : Dense I.supportᶜ) :
    NonzeroOnComponents I := by
  intro p
  obtain ⟨q,hq,he⟩ := hd.inter_open_nonempty _ (component_open h p)
    ⟨p,mem_connectedComponent⟩
  exact ⟨q,hq,by rw [I.off_support he]; exact top_ne_bot⟩

theorem stalk_zero_of_interior (h : IsComplexSpace R) (hr : Reduced R)
    (hx : x ∈ interior I.support) : I.atPoint x = ⊥ := by
  have := hr x
  have he : I.support =ᶠ[𝓝 x] Set.univ := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact iff_of_true hy (mem_univ _)
  refine bot_unique ((supported I x).trans ?_)
  rw [vanishing_congr he]
  exact ((Branches.germ_top h x).trans Ideal.radical_bot_of_isReduced).le

theorem NonzeroOnComponents.dense (hi : NonzeroOnComponents I)
    (h : IsComplexManifold R) (hf : LocallyFinitelyGenerated I.asModule) :
    Dense I.supportᶜ := by
  intro p
  have hn : ¬ connectedComponent p ⊆ I.support := by
    intro hs
    obtain ⟨q,hq,he⟩ := hi p
    exact he (stalk_zero_of_interior (example_2_31_i h) (manifold_reduced h)
      (mem_interior_iff_mem_nhds.mpr (mem_of_superset ((component_open h p).mem_nhds hq) hs)))
  have e := complement_dense (example_2_31_i h) (by rw [manifold_regular h]; exact subset_univ _)
    (component_open h p) isPreconnected_connectedComponent (analytic_support I hf) hn
  exact closure_mono (show connectedComponent p \ I.support ⊆ I.supportᶜ from fun _ hy ↦ hy.2)
    (e mem_connectedComponent)

theorem nonzero_iff (h : IsComplexManifold R) (hc : I.IsCoherent) :
    NonzeroOnComponents I ↔ Dense I.supportᶜ :=
  ⟨fun hi ↦ hi.dense h hc.1,nonzero_of_dense h⟩

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
