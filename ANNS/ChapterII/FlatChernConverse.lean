module

public import ANNS.ChapterII.FlatChernTorsion

/-! # ANNS II.3.86–88. Converse to both parts of Mini-Exercise II.3.88 by the torsion calculation in I.7.23. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Transition ExponentialSequence
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X]
    {ι : Type}



variable (hX : LocallyContractibleSpace X)
include hX

variable [Module.Finite ℤ (IntegralSingularHomology X 1)]

theorem mini_exercise_3_88_ii_iff :
    (∀ F : CousinData.Flat.Presented X ℂˣ ℂ,
      F.space.atlas.Isomorphic (Transition.productAtlas X)) ↔
        Module.IsTorsionFree ℤ (IntegralSingularHomology X 1) := by
  constructor
  · intro h
    obtain ⟨e⟩ := mini_exercise_7_23 X
    apply Submodule.isTorsionFree_iff_torsion_eq_bot.mpr
    apply le_antisymm _ bot_le
    intro y hy
    obtain ⟨⟨z,hz⟩,he⟩ := e.surjective ⟨y,hy⟩
    obtain ⟨ι,c,hc,rfl⟩ := (torsion_range hX z).mpr hz
    let F : CousinData.Flat.Presented X ℂˣ ℂ := ⟨(Datum.mk ι c).bundle ℂ,hc⟩
    have hzero : chern c = 0 := (chern_zero_iff_product F.space).mpr (h F)
    have hk : (⟨singularChern c,hz⟩ :
        Submodule.torsion ℤ (SingularCohomology X ℤ 2)) = 0 :=
      Subtype.ext (show singularChern c = 0 by rw [singularChern,hzero,map_zero])
    rw [hk,map_zero] at he
    exact (show y = 0 from congrArg Subtype.val he.symm)
  · intro h
    exact mini_exercise_3_88_ii_lc hX

theorem mini_exercise_3_88_i_iff :
    Function.Injective (Sheaf.H.map.{0} (coefficient X (fromInteger ℂ 1)) 2) ↔
      Module.IsTorsionFree ℤ (IntegralSingularHomology X 1) :=
  flat_trivial_iff.symm.trans (mini_exercise_3_88_ii_iff hX)

theorem exists_nontrivial_flat
    (h : ¬ Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)) :
    ∃ F : CousinData.Flat.Presented X ℂˣ ℂ,
      ¬ F.space.atlas.Isomorphic (Transition.productAtlas X) :=
  not_forall.mp (mt (mini_exercise_3_88_ii_iff hX).mp h)

end ANNS.ChapterII.ContinuousAtlas
