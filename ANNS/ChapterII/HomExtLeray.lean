module

public import ANNS.ChapterII.HomExtNatural
public import ANNS.ChapterII.HomExtCech
public import ANNS.ChapterII.CechGlobalComparison

/-! # ANNS II.3.47, II.3.61, II.3.108. The fixed-cover and direct-limit formulas for Ext, with the canonical comparison. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.HomExt

open Modules InternalHom SheafModules
open OrderedCech OrderedCech.Comparison CategoryTheory.Abelian
attribute [local instance] ANNS.ChapterII.sections_additive has_ext enough
universe u
variable {X : RingedSpace.{u}} {L M N P : Modules.Mod X}
    {C : ShortComplex (Modules.Mod X)} {n : ℕ} (hm : FiniteLocallyFree M)

open Obstruction SplittingClass
variable {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}

theorem cech_pre (hl : FiniteLocallyFree L) (f : L ⟶ M) (x : Ext.{u} M N 1) :
    cech hl N ((Ext.mk₀ f).comp x (zero_add 1)) =
      globalCoeff ((Underlying.forgetAb (ring X)).map (pre f N)) 1 (cech hm N x) := by
  apply (first (homSheaf L N)).injective
  rw [first_natural,cech,cech,AddEquiv.trans_apply,AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,derived_pre hm hl]

def leray (hu : Leray ((F M).obj N) U) (n : ℕ) :
    Ext.{u} M N n ≃+ Hc ((F M).obj N) U n :=
  (equiv hm N n).trans (AddEquiv.ofBijective (kappa ((F M).obj N) n hu.1)
    (leray_bijective hu n)).symm

variable (hu : Leray ((F M).obj N) U)

theorem leray_apply (x : Ext.{u} M N n) :
    kappa ((F M).obj N) n hu.1 (leray hm hu n x) = send hm N n x :=
  (AddEquiv.ofBijective _ (leray_bijective hu n)).apply_symm_apply _

theorem leray_refine (r : Refinement U V) (hv : Leray ((F M).obj N) V) (x : Ext.{u} M N n) :
    onH ((F M).obj N).obj r n (leray hm hu n x) = leray hm hv n x := by
  apply (leray_bijective hv n).1
  rw [kappa_refine r hu.1 hv.1,leray_apply,leray_apply]

variable [T2Space X] [ParacompactSpace X]

def global (N : Modules.Mod X) (n : ℕ) :
    Ext.{u} M N n ≃+ Global ((F M).obj N) n :=
  (equiv hm N n).trans (AddEquiv.ofBijective (globalMap ((F M).obj N) n).hom
    (global_bijective _ _)).symm

theorem global_apply (x : Ext.{u} M N n) :
    globalMap ((F M).obj N) n (global hm N n x) = send hm N n x :=
  (AddEquiv.ofBijective (globalMap ((F M).obj N) n).hom
    (global_bijective _ _)).apply_symm_apply _

theorem leg_leray (x : Ext.{u} M N n) :
    leg ((F M).obj N).obj n hu.1 (leray hm hu n x) = global hm N n x := by
  apply (global_bijective _ _).1
  rw [OrderedCech.Comparison.global_apply,leray_apply,global_apply]

theorem global_one (x : Ext.{u} M N 1) : global hm N 1 x = cech hm N x := by
  apply (global_bijective _ _).1
  rw [global_apply]
  refine (compare_derived hm x).symm.trans ?_
  refine Eq.trans ?_ (first_apply (homSheaf M N) (cech hm N x))
  rw [cech,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]

end ANNS.ChapterII.Ringed.HomExt
