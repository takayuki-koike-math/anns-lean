module

public import ANNS.ChapterI.TopologicalDualCohomology

/-! # ANNS I.6.54: the transpose has strongly closed range

Openness onto the image is the common consequence of the Frechet and
strict LF hypotheses in I.6.52(ii). Its transpose range is exactly the
kernel of restriction to the original kernel, a strongly continuous map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.DualPair

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable [IsTopologicalAddGroup E]
variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [PolynormableSpace ℂ F]

/-- Exactness of the strong transpose, with the genuine strong subspace topology. -/
theorem strongTranspose_range (f : E →L[ℂ] F) (ho : IsOpenMap f.rangeRestrict) :
    (ContinuousLinearMap.precomp ℂ f).range = QuotientDual.annihilator f.ker := by
  ext l
  have h := ANNS.Frechet.transpose_range_eq_annihilator_of_open f ho
  constructor
  · rintro ⟨k, rfl⟩
    ext x
    change k (f x.val) = 0
    rw [show f x.val = 0 from x.property, map_zero]
  · intro hl
    have ha : l ∈ weakAnnihilator f.ker := by
      intro x hx
      exact congrArg (fun t : StrongDual ℂ f.ker ↦ t ⟨x, hx⟩) hl
    rw [← h] at ha
    exact ha

variable [ContinuousSMul ℂ E]

/-- I.6.54: an open map onto its image has strongly closed transpose range. -/
theorem strongTranspose_closed (f : E →L[ℂ] F) (ho : IsOpenMap f.rangeRestrict) :
    IsClosed (Set.range (ContinuousLinearMap.precomp ℂ f :
      StrongDual ℂ F →L[ℂ] StrongDual ℂ E)) := by
  have he : Set.range (ContinuousLinearMap.precomp ℂ f :
      StrongDual ℂ F →L[ℂ] StrongDual ℂ E) =
      (QuotientDual.annihilator f.ker : Set (StrongDual ℂ E)) := by
    exact congrArg SetLike.coe (strongTranspose_range f ho)
  rw [he]
  exact (ContinuousLinearMap.precomp ℂ f.ker.subtypeL).isClosed_ker

end ANNS.DualPair
