module

public import ANNS.ChapterIII.RieszTests
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # ANNS III.2.82. Embedding the smooth real tests in continuous functions of compact support on Ω. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory MeasureTheory.Measure Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

variable {n : ℕ} {Ω : Opens (H n)}

abbrev RTest (Ω : Opens (H n)) := TestFunction Ω ℝ ⊤

theorem compact_restrict {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : TestFunction Ω F ⊤) :
    HasCompactSupport (fun z : Ω ↦ ψ z) := by
  have hk : IsCompact ((Subtype.val : Ω → H n) ⁻¹' tsupport ψ) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact ψ.hasCompactSupport
    · simpa using ψ.tsupport_subset
  exact hk.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset_preimage _ continuous_subtypeVal)

def inclusion (Ω : Opens (H n)) : RTest Ω →ₗ[ℝ] C_c(Ω,ℝ) where
  toFun ψ := ⟨⟨_,ψ.continuous.comp continuous_subtypeVal⟩,compact_restrict ψ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inclusion_apply (ψ : RTest Ω) (x : Ω) : inclusion Ω ψ x = ψ x := rfl

theorem inclusion_inj (Ω : Opens (H n)) : Injective (inclusion Ω) := by
  intro f g h
  ext x
  by_cases hx : x ∈ Ω
  · exact congrArg (fun u : C_c(Ω,ℝ) ↦ u ⟨x,hx⟩) h
  rw [f.zero_on_compl hx,g.zero_on_compl hx]

theorem nonneg_inclusion (ψ : RTest Ω) : 0 ≤ inclusion Ω ψ ↔ ∀ x, 0 ≤ ψ x := by
  refine ⟨fun h x ↦ ?_,fun h x ↦ h x⟩
  by_cases hx : x ∈ Ω
  · exact h ⟨x,hx⟩
  exact le_of_eq (show ψ x = 0 from ψ.zero_on_compl hx).symm

theorem bump {K : Set (H n)} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ ψ : RTest Ω,(∀ x,0 ≤ ψ x) ∧ ∀ x ∈ K, ψ x = 1 := by
  obtain ⟨L,hl,hi,ho⟩ := exists_compact_between hk Ω.isOpen hs
  obtain ⟨g,hg,hr,hs',he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hk.isClosed hi
  have ht : tsupport g ⊆ L := closure_minimal (hs'.subset.trans interior_subset) hl.isClosed
  exact ⟨⟨g,hg,hl.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans ho⟩,
    fun x ↦ (hr (mem_range_self x)).1,fun x hx ↦ (he x).mp hx⟩

end ANNS.ChapterIII.Plurisubharmonic.Representation
