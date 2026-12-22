module

public import ANNS.ChapterIII.FrameFormPull
public import ANNS.ChapterIII.PositiveTestRestriction

/-! # ANNS III.2.100. The Gram factor after a holomorphic substitution is sampled by a single pulled back test -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

open Jacobian Plurisubharmonic.Representation

variable {D : Opens (H n)} {F G : H n → H n} {z : H n}

theorem sample_pull (h : Biholomorphic F G Ω D) (η : Field (Test D) n) (hz : z ∈ Ω)
    (L : H p →L[ℂ] H n) :
    sample L (ev z (pullTest h η)) =
      sample ((fderiv ℂ F z).comp L) (ev (F z) η) := by
  rw [sample_apply,sample_apply,← include_ev,pullTest_apply h η hz,include_ev]
  exact (realize_pull (fderiv ℂ F z) (fun i ↦ L (paired p i)) _).symm

theorem sample_gram (h : Biholomorphic F G Ω D) (hz : z ∈ Ω)
    (L : H p →L[ℂ] H n) (φ : Test D) (he : φ (F z) = 1) :
    sample L (ev z (pullTest h (φ ⊗ₜ[ℂ] traceForm p n))) =
      (J ((fderiv ℂ F z).comp L) : ℂ) := by
  rw [sample_pull h _ hz,ev_simple,he,one_smul,sample_apply,trace_value]

theorem gram_zero_comp (L : H p →L[ℂ] H n) (M : H n →L[ℂ] H m) (he : J L = 0) :
    J (M.comp L) = 0 := by
  apply Complex.ofReal_eq_zero.mp
  rw [← trace_value]
  exact (realize_pull M (fun i ↦ L (paired p i)) (traceForm p m)).trans
    ((realize_apply _ _).trans (sample_zero L he _))

end ANNS.ChapterIII.Bidegree.Frame
