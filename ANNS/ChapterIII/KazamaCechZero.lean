module

public import ANNS.ChapterIII.KazamaInvariant
public import ANNS.ChapterIII.KazamaDichotomy

/-! # ANNS III.2.199. The zero-cocycles with their subspace topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
variable (A : Windows a) (c : Circular U) (hu : ‖u‖ = 1)

abbrev H0 (A : Windows a) (p : stable u U) :=
  ↥(LinearMap.ker (differential A p).toLinearMap)
abbrev Fixed (p : stable u U) := ↥(LinearMap.ker (operator p).toLinearMap)

theorem diagonal_fixed (b : Fixed (c hu)) :
    differential A (c hu) (diagonal A b.val) = 0 := by
  rw [differential_diagonal,show operator (c hu) b.val = 0 from b.property,map_zero]

def zeroIso : H0 A (c hu) ≃L[ℂ] Fixed (c hu) where
  toFun f := ⟨bandMean A.mpos A.second f.val.2,match_fixed A (c hu) f.val f.property⟩
  invFun b := ⟨diagonal A b.val,diagonal_fixed A c hu b⟩
  left_inv f := Subtype.ext (diagonal_match A c hu f.val f.property)
  right_inv b := Subtype.ext (mean_embed A.mpos A.second b.val)
  map_add' f g := Subtype.ext ((bandMean A.mpos A.second).map_add f.val.2 g.val.2)
  map_smul' b f := Subtype.ext ((bandMean A.mpos A.second).map_smul b f.val.2)
  continuous_toFun := ((bandMean A.mpos A.second).continuous.comp
    (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := ((diagonal A).continuous.comp continuous_subtypeVal).subtype_mk _

theorem zeroIso_apply (f : H0 A (c hu)) :
    (zeroIso A c hu f).val = bandMean A.mpos A.second f.val.2 := rfl

theorem zeroIso_symm (b : Fixed (c hu)) :
    ((zeroIso A c hu).symm b).val = diagonal A b.val := rfl

def starZero (k : Nonresonant u) : H0 A (circular_star hu) ≃L[ℂ] ℂ :=
  (zeroIso A circular_star hu).trans (kernel _ hu k)

def starOne (d : Bound u) : One A (circular_star hu) ≃L[ℂ] ℂ :=
  (oneIso A circular_star hu).trans (quotient _ hu d)

end ANNS.ChapterIII.Kazama.Suspension

