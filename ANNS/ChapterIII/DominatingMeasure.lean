module

public import ANNS.ChapterIII.PositiveRegular
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # ANNS III.1.6. A finite reference measure for countably many positive tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000

namespace ANNS.ChapterIII.Bidegree.MeasureCoefficients

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open MeasureTheory Matrix Positivity OneOne
open scoped ComplexOrder ENNReal NNReal Matrix

variable {U : Opens (H n)} {μ ν : Measure (H n)} {f g : H n → ℂ}

theorem restricted_sigmaFinite (h : LocallyIntegrableOn (fun _ ↦ (1:ℂ)) U μ) :
    SigmaFinite (μ.restrict U) := by
  have : LocallyCompactSpace (↥(U : Set (H n))) := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hσ : IsSigmaCompact (U : Set (H n)) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,hU⟩ := hσ
  have hk (i) : K i ⊆ U := hU ▸ subset_iUnion K i
  refine Measure.sigmaFinite_of_countable ((Set.countable_range K).insert (U : Set (H n))ᶜ) ?_ ?_
  · rintro s (rfl | ⟨i,rfl⟩)
    · rw [Measure.restrict_apply' U.isOpen.measurableSet,compl_inter_self,measure_empty]
      exact ENNReal.zero_lt_top
    · have hfin := h.integrableOn_compact_subset (hk i) (hK i)
      rw [integrableOn_const_iff] at hfin
      rw [Measure.restrict_apply' U.isOpen.measurableSet,inter_eq_self_of_subset_left (hk i)]
      exact hfin.resolve_left (by simp)
  · rw [sUnion_insert,sUnion_range,hU,compl_union_self]

/-- A measure on the ambient space obtained from the local positive measure,
discarding arbitrary values outside the given domain. -/
theorem represented {S : Test U → ℂ} (hs : IsPositiveMeasure U S) :
    ∃ ν : Measure (H n), SigmaFinite ν ∧ LocallyIntegrableOn (fun _ ↦ (1:ℂ)) U ν ∧
      ∀ φ : Test U, S φ = ∫ x, φ x ∂ν := by
  obtain ⟨μ,hm,he⟩ := hs
  refine ⟨μ.restrict U,restricted_sigmaFinite hm,?_,?_⟩
  · apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
    intro K hk hc
    exact (hm.integrableOn_compact_subset hk hc).mono_measure Measure.restrict_le_self
  · intro φ
    rw [he]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx ↦ φ.zero_on_compl hx)).symm

theorem common {ι : Type} [Countable ι] (m : ι → Measure (H n)) [∀ i, SigmaFinite (m i)] :
    ∃ μ : Measure (H n), IsFiniteMeasure μ ∧ ∀ i, m i ≪ μ := by
  obtain ⟨μ,hm,ha,_⟩ := exists_isFiniteMeasure_absolutelyContinuous (Measure.sum m)
  exact ⟨μ,hm,fun i ↦ (Measure.le_sum m i).absolutelyContinuous.trans ha⟩

end ANNS.ChapterIII.Bidegree.MeasureCoefficients
