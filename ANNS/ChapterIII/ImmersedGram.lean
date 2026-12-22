module

public import ANNS.ChapterIII.PulledVolume

/-! # ANNS III.2.100. Nonvanishing of the induced density when the coordinate map admits a local left inverse -/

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

theorem gram_id (p : ℕ) : J (.id ℂ (H p)) = 1 := by
  apply Complex.ofReal_injective
  rw [J_gram]
  simp

theorem gram_positive {z : H p} {F : H p → H n} {G : H n → H p}
    (hf : DifferentiableAt ℂ F z) (hg : DifferentiableAt ℂ G (F z))
    (he : G ∘ F =ᶠ[𝓝 z] id) : 0 < J (fderiv ℂ F z) := by
  have hd : (fderiv ℂ G (F z)).comp (fderiv ℂ F z) = .id ℂ (H p) := by
    rw [← fderiv_comp z hg hf,he.fderiv_eq,fderiv_id]
  refine lt_of_le_of_ne (J_nonneg _) (fun h ↦ ?_)
  have hz := gram_zero_comp _ (fderiv ℂ G (F z)) h.symm
  rw [hd,gram_id] at hz
  exact one_ne_zero hz

end ANNS.ChapterIII.Bidegree.Frame
