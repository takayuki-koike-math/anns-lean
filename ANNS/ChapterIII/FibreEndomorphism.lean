module

public import ANNS.ChapterIII.FiniteFibreQuotient

/-! # ANNS III.2.107–108. Descending an endomorphism along a fibre quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace ANNS.ChapterIII.L2Existence


variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (j : E →ₗ[ℂ] F) (t : Module.End ℂ E)

def descend (hj : Surjective j) (ht : j.ker ≤ (j.comp t).ker) : Module.End ℂ F :=
  LinearMap.liftOfSurjective hj ⟨j.comp t,ht⟩

theorem descend_apply (hj : Surjective j) (ht : j.ker ≤ (j.comp t).ker) (x : E) :
    descend j t hj ht (j x) = j (t x) :=
  LinearMap.equivOfSurjective_apply hj ht

theorem exists_descend (hj : Surjective j) (ht : j.ker ≤ (j.comp t).ker) :
    ∃ T : Module.End ℂ F, ∀ x, T (j x) = j (t x) :=
  ⟨descend j t hj ht,descend_apply j t hj ht⟩

end ANNS.ChapterIII.L2Existence
