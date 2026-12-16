module

public import ANNS.ChapterII.CechBaseFunctor
public import ANNS.ChapterII.CechBaseDerived
public import ANNS.ChapterII.CechBaseKappa

/-! # ANNS II.3.79–81. The two comparison squares for arbitrary continuous maps, coefficients and coverings. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}

variable (f : Y ⟶ X) (a : F ⟶ (push f).obj G)


theorem onCoh_unit (x : Hc F U n) :
    hm (family f U) (adjoint f a) n (onCoh f (unit f F) U n x) = onCoh f a U n x := by
  obtain ⟨z,hz,rfl⟩ := cl_surj x
  rw [cl_onC,cl_cm,cl_onC]
  exact cl_eq_mk _ _ _ _ (funext fun t ↦ (sec_unit f a (meet U t) (z t)).symm)

theorem pullSheaf_kappa (hu : iSup U = ⊤) (x : Hc F U n) :
    pullSheaf f a n (kappa F n hu x) =
      kappa G n (cover f hu) (onCoh f a U n x) := by
  rw [pullSheaf,AddMonoidHom.comp_apply,extPull_kappa,← kappa_natural,onCoh_unit]

theorem pullSheaf_global (x : Global F n) :
    pullSheaf f a n (globalMap F n x) = globalMap G n (pullGlobal f a n x) := by
  obtain ⟨D,z,rfl⟩ := global_rep _ _ x
  rw [global_apply,pullSheaf_kappa,pullGlobal_leg,global_apply]

theorem pullSheaf_refine {κ : Type u} {W : κ → Opens Y}
    (hu : iSup U = ⊤) (hw : iSup W = ⊤)
    (r : Refinement (family f U) W) (x : Hc F U n) :
    pullSheaf f a n (kappa F n hu x) =
      kappa G n hw (onH G.obj r n (onCoh f a U n x)) := by
  rw [pullSheaf_kappa,kappa_refine r (cover f hu) hw]

theorem pullSheaf_via_cech [T2Space X] [ParacompactSpace X] (x : Hs F n) :
    pullSheaf f a n x = globalMap G n
      (pullGlobal f a n ((AddEquiv.ofBijective (globalMap F n).hom (global_bijective F n)).symm x)) := by
  rw [← pullSheaf_global]
  exact congrArg (pullSheaf f a n)
    ((AddEquiv.ofBijective (globalMap F n).hom (global_bijective F n)).apply_symm_apply x).symm

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
