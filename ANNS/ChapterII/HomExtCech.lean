module

public import ANNS.ChapterII.HomExtDerived

/-! # ANNS II.3.47, II.3.61, II.3.108. Yoneda extensions as Čech classes and the local formula σⱼ − σᵢ. -/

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
variable {ι : Type u} {U : ι → Opens X}

def cech (N : Modules.Mod X) : Ext.{u} M N 1 ≃+ Global (ab (homSheaf M N)) 1 :=
  (derived hm N 1).trans (first (homSheaf M N)).symm

theorem cech_formula (h : C.ShortExact) (a : M ⟶ C.X₃)
    (hu : iSup U = ⊤) (b : Lifts C a U) :
    cech hm C.X₁ ((Ext.mk₀ a).comp h.extClass (zero_add 1)) =
      leg (ab (homSheaf M C.X₁)).obj 1 hu (b.rep h hm).classOf := by
  apply (first (homSheaf M C.X₁)).injective
  rw [cech,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,derived_connecting,b.formula]

theorem cech_extClass (h : C.ShortExact) (hq : FiniteLocallyFree C.X₃)
    (hu : iSup U = ⊤) (b : Lifts C (𝟙 C.X₃) U) :
    cech hq C.X₁ h.extClass =
      leg (ab (homSheaf C.X₃ C.X₁)).obj 1 hu (b.rep h hq).classOf := by
  rw [← cech_formula,Ext.mk₀_id_comp]

theorem cech_zero (h : C.ShortExact) (hq : FiniteLocallyFree C.X₃) :
    h.extClass = 0 ↔ Nonempty C.Splitting := by
  rw [← (derived hq C.X₁ 1).injective.eq_iff,map_zero,derived_extClass,split_iff]

theorem cech_post (g : N ⟶ P) (x : Ext.{u} M N 1) :
    cech hm P (x.comp (Ext.mk₀ g) (add_zero 1)) =
      globalCoeff ((Underlying.forgetAb (ring X)).map (post M g)) 1 (cech hm N x) := by
  apply (first (homSheaf M P)).injective
  rw [first_natural,cech,cech,AddEquiv.trans_apply,AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,derived_post]

end ANNS.ChapterII.Ringed.HomExt
