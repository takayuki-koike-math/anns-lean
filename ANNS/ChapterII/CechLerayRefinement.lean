module

public import ANNS.ChapterII.CechLerayComparison
public import ANNS.ChapterII.CechComparisonInjectivity
public import ANNS.ChapterII.CechComparisonLimit

/-! # ANNS II.Ex.3(iv,v). Injectivity of the maps out of a Leray covering -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

theorem exercise_II_3_v (r : Refinement U V) (hl : Leray F U) (hv : iSup V = ⊤) (n : ℕ) :
    Function.Injective (pullH F.obj n r) :=
  exercise_II_3_iv F n r (comparison F n hl.1) (comparison F n hv)
    (comparison_refine F n hl.1 hv r) (leray_bijective hl n).1

theorem leray_leg_injective (hl : Leray F U) (n : ℕ) :
    Function.Injective (leg F.obj n hl.1) := by
  intro a b hab
  apply (leray_bijective hl n).1
  rw [← global_apply,← global_apply,hab]

theorem leray_refinement_iso (r : Refinement U V) (hl : Leray F U) (hv : Leray F V) (n : ℕ) :
    IsIso (pullH F.obj n r) := by
  have := theorem_3_79_ii hl n
  have := theorem_3_79_ii hv n
  have e := comparison_refine F n hl.1 hv.1 r
  have w : pullH F.obj n r = comparison F n hl.1 ≫ inv (comparison F n hv.1) := by
    rw [← e,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  rw [w]
  infer_instance

theorem global_degree_one_injective (F : AbSheaf X) :
    Function.Injective (globalMap F 1) := by
  apply (injective_iff_map_eq_zero (globalMap F 1).hom).mpr
  intro z hz
  obtain ⟨D,y,rfl⟩ := global_rep F 1 z
  have e : kappa F 1 D.total y = 0 := (global_apply _ _ _ _).symm.trans hz
  rw [show y = 0 from degree_one_inj F D.total (e.trans (map_zero _).symm)]
  exact map_zero _

end Comparison

end OrderedCech

end ANNS.ChapterII
