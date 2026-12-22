module

public import ANNS.ChapterIII.FibreEvaluation

/-! # ANNS III.2.107–108. Finite-dimensionality from an auxiliary coordinate map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace ANNS.ChapterIII.L2Existence


variable {E F G : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]

theorem finite_range {j : E →ₗ[ℂ] F} {t : E →ₗ[ℂ] G} (he : j.ker = t.ker) :
    FiniteDimensional ℂ j.range := by
  have : FiniteDimensional ℂ (E ⧸ j.ker) := by
    rw [he]
    exact FiniteDimensional.of_injective t.quotKerEquivRange.toLinearMap t.quotKerEquivRange.injective
  exact FiniteDimensional.of_injective j.quotKerEquivRange.symm.toLinearMap
    j.quotKerEquivRange.symm.injective

theorem surjective_of_closed {j : E →ₗ[ℂ] F} (hd : DenseRange j)
    (h : FiniteDimensional ℂ j.range) : Surjective j := by
  have he : IsClosed (Set.range j) := j.range.isClosed_of_finiteDimensional
  intro y
  change y ∈ Set.range j
  rw [← he.closure_eq]
  exact hd y

theorem finite_of_finite_range {j : E →ₗ[ℂ] F} (hd : DenseRange j)
    (h : FiniteDimensional ℂ j.range) : FiniteDimensional ℂ F :=
  Module.Finite.of_surjective j.range.subtype fun y ↦ ⟨⟨y,surjective_of_closed hd h y⟩,rfl⟩

end ANNS.ChapterIII.L2Existence
