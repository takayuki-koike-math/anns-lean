module

public import ANNS.ChapterIII.ComplementPhase
public import ANNS.ChapterIII.CoframeGram

/-! # ANNS III.2.105. Perfection of the top-degree wedge pairing -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

theorem top_coord (S : Idx n) (v : Alg n) :
    density n (v * blade Sᶜ) = gram v (blade S) * phase Sᶜ := by
  refine blades (fun w ↦ density n (w * blade Sᶜ) = gram w (blade S) * phase Sᶜ)
    ?_ (by simp) ?_ ?_ v
  · intro T
    rw [density_left,gram_basis]
    by_cases e : S = T
    · simp [e]
    · simp [e,Ne.symm e]
  · intro a b ha hb
    rw [add_mul,map_add,ha,hb,gram_add,add_mul]
  · intro z a ha
    rw [smul_mul_assoc,map_smul,ha,gram_smul,smul_eq_mul,mul_assoc]

theorem density_ext (h : ∀ t,density n (v * t) = density n (w * t)) : v = w := by
  apply (exteriorBasis n).repr.injective
  ext S : 1
  have he := h (blade Sᶜ)
  rw [top_coord,top_coord,gram_coeff,gram_coeff] at he
  exact mul_right_cancel₀ (phase_ne _) he

theorem pair_ext (h : ∀ t,density n (v * barAlg n t) = density n (w * barAlg n t)) : v = w :=
  density_ext fun t ↦ by simpa only [barAlg_twice] using h (barAlg n t)

end ANNS.ChapterIII.Bidegree.FiberHodge
