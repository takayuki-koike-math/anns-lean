module

public import ANNS.ChapterIII.PuncturedQuotient

/-! # ANNS III.2.79. The injection from the quotient to sheaf cohomology and its action on the logarithmic generator. -/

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

def obstructionLine : ℂ →+ Hs (GX space ℂ) 1 where
  toFun z := obstruction structureAtlas (z • logSection)
  map_zero' := by rw [zero_smul,map_zero]
  map_add' z w := by rw [add_smul,map_add]

theorem obstructionLine_injective : Function.Injective obstructionLine := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have h := (zero_iff (z • logSection)).mpr hz
  rwa [map_smul,normalized_log,smul_eq_mul,mul_one] at h

theorem obstruction_factor (s : HH) :
    obstructionLine (normalized s) = obstruction structureAtlas s := by
  apply sub_eq_zero.mp
  change obstruction structureAtlas (normalized s • logSection) - _ = _
  rw [← map_sub,← zero_iff,map_sub,map_smul,normalized_log,smul_eq_mul,mul_one,sub_self]

def quotientInjection : (HH ⧸ LinearMap.range globalAdd) →+ Hs (GX space ℂ) 1 :=
  obstructionLine.comp quotient.toLinearMap.toAddMonoidHom

theorem quotientInjection_injective : Function.Injective quotientInjection :=
  obstructionLine_injective.comp quotient.injective

theorem quotientInjection_mk (s : HH) :
    quotientInjection (Submodule.Quotient.mk s) = obstruction structureAtlas s :=
  obstruction_factor s

theorem log_nonzero : obstruction structureAtlas logSection ≠ 0 := by
  rw [Ne,← zero_iff,normalized_log]
  exact one_ne_zero

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
