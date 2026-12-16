module

public import ANNS.ChapterII.LocalDRTerm

/-! # ANNS II.3.65, II.3.73. Transport of local scalar actions and zero terms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}

namespace Weights
variable (w : Weights E Q) (e : LinearOpenPresheaf.Iso P Q)

def pullback (hp : Glues P) : Weights E P where
  glues := hp
  act U a := (e.component U).symm.toLinearMap.comp ((w.act U a).comp (e.component U).toLinearMap)
  congr U a b h s := congrArg (e.component U).symm (w.congr U a b h (e.component U s))
  add U a b s := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,w.add,map_add]
  mul U a b s := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,w.mul,LinearEquiv.apply_symm_apply]
  const U z s := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,w.const,map_smul,
      LinearEquiv.symm_apply_apply]
  natural {V U} i a s := by
    apply (e.component V).injective
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,e.natural,
      LinearEquiv.apply_symm_apply,w.natural]

def empty (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (hp : Glues P) (hs : ∀ U, Subsingleton (P.obj U)) : Weights E P where
  glues := hp
  act _ _ := 0
  congr U _ _ _ _ := (hs U).elim _ _
  add U _ _ _ := (hs U).elim _ _
  mul U _ _ _ := (hs U).elim _ _
  const U _ _ := (hs U).elim _ _
  natural {V _} _ _ _ := (hs V).elim _ _

end Weights

end ANNS.ChapterII.LocalDeRham
