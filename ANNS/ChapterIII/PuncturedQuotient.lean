module

public import ANNS.ChapterIII.PuncturedSections

/-! # ANNS III.2.79. The quotient H(X)/(O(X)+O̅(X)) on ℂ∗ is isomorphic to ℂ, via the normalized period. -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

open ANNS.ChapterIII.Pluriharmonic.Punctured
variable {F : ℂ → ℂ}

def normalized : HH →ₗ[ℂ] ℂ := ((Real.pi:ℂ) * Complex.I)⁻¹ • periods

def logSection : HH := sectionOf (on_plane logNorm_pluri)

theorem normalized_formula (s : HH) :
    normalized s = ((Real.pi:ℂ) * Complex.I)⁻¹ * period (representative s) := rfl

theorem normalized_log : normalized logSection = 1 := by
  rw [normalized_formula,logSection,period_eq logNorm_pluri,logNorm_period,inv_mul_cancel₀
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)]

theorem normalized_surjective : Function.Surjective normalized :=
  fun z ↦ ⟨z • logSection,by rw [map_smul,normalized_log,smul_eq_mul,mul_one]⟩

theorem zero_iff (s : HH) : normalized s = 0 ↔ obstruction structureAtlas s = 0 := by
  have h := obstruction_period (representative_on s)
  rw [representative_section] at h
  rw [h,normalized_formula,mul_eq_zero,or_iff_right (inv_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero))]

def globalAdd : (pairs structureAtlas).functions.sections ⊤ →ₗ[ℂ] HH :=
  (pairs structureAtlas).functions.applyLinear _ q (q_mem structureAtlas) ⊤

theorem global_range : LinearMap.range globalAdd = LinearMap.ker normalized := by
  ext s
  rw [LinearMap.mem_ker,zero_iff]
  exact (HolBundle.Presentation.RealComparison.section_kernel (additive_short structureAtlas) s).symm

def quotient : (HH ⧸ LinearMap.range globalAdd) ≃ₗ[ℂ] ℂ :=
  (Submodule.quotEquivOfEq _ _ global_range).trans
    (normalized.quotKerEquivOfSurjective normalized_surjective)

theorem quotient_formula (s : HH) :
    quotient (Submodule.Quotient.mk s) = coefficient (representative s) := by
  change normalized s = _
  rw [normalized_formula,Punctured.coefficient,div_eq_mul_inv,mul_comm]

theorem quotient_log : quotient (Submodule.Quotient.mk logSection) = 1 := normalized_log

theorem quotient_finrank : Module.finrank ℂ (HH ⧸ LinearMap.range globalAdd) = 1 :=
  quotient.finrank_eq.trans (Module.finrank_self ℂ)

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
