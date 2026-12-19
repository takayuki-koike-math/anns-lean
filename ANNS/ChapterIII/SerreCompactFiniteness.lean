module

public import ANNS.ChapterIII.SerreSheafGroup
public import ANNS.ChapterIII.BundleCoherence

/-! # ANNS III.2.121. Finiteness and separation in all degrees, including mixed dimensions -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

/-- A finite subcover suffices even when the chart dimensions differ. -/
theorem compact_countable (A : Atlas X) [CompactSpace X] :
    SecondCountableTopology X := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (A.chart x).e.source) (fun x ↦ (A.chart x).e.open_source)
    (fun x _ ↦ mem_iUnion.mpr ⟨x,A.mem x⟩)
  have : ∀ i : s, SecondCountableTopology (A.chart i.val).e.source :=
    fun i ↦ (A.chart i.val).e.toHomeomorphSourceTarget.secondCountableTopology
  apply secondCountableTopology_of_countable_cover
    (U := fun i : s ↦ (A.chart i.val).e.source) (fun i ↦ (A.chart i.val).e.open_source)
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩

variable {M : Coefficients A} [T2Space X] [CompactSpace X]

theorem lemma_2_121_i (h : Modules.FiniteLocallyFree M) (q : ℕ) :
    FiniteDimensional ℂ (Group A M q) ∧ T2Space (Group A M q) := by
  have := compact_countable A
  have : CompactSpace A.object.space := inferInstanceAs (CompactSpace X)
  exact CartanSerre.finite_hausdorff (example_2_31_i A.manifold)
    (corollary_2_16 A.manifold h) q

end Serre

end ANNS.ChapterIII.ComplexGeometry
