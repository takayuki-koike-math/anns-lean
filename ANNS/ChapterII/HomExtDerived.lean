module

public import ANNS.ChapterII.HomExtBijective

/-! # ANNS II.3.47, II.3.61, II.3.108. The comparison for modules and its compatibility with the extension class. -/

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

def equiv (N : Modules.Mod X) (n : ℕ) : Ext.{u} M N n ≃+ H M N n :=
  AddEquiv.ofBijective (send hm N n) (bijective hm N n)

def derived (N : Modules.Mod X) (n : ℕ) :
    Ext.{u} M N n ≃+ (Underlying.D (ring X) n).obj (homSheaf M N) :=
  (equiv hm N n).trans (Underlying.compare (homSheaf M N) n).symm

theorem compare_derived (x : Ext.{u} M N n) :
    Underlying.compare (homSheaf M N) n (derived hm N n x) = send hm N n x :=
  (Underlying.compare (homSheaf M N) n).apply_symm_apply _

theorem derived_post (f : N ⟶ P) (x : Ext.{u} M N n) :
    derived hm P n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (Underlying.D (ring X) n).map (post M f) (derived hm N n x) := by
  apply (Underlying.compare (homSheaf M P) n).injective
  rw [compare_derived,Underlying.compare_natural,compare_derived,send_map]
  rfl

theorem derived_delta (h : C.ShortExact) (x : Ext.{u} M C.X₃ n) :
    derived hm C.X₁ (n+1) (x.comp h.extClass rfl) =
      Underlying.δ (post_exact (framed hm) h) n (derived hm C.X₃ n x) := by
  apply (Underlying.compare (homSheaf M C.X₁) (n+1)).injective
  rw [compare_derived,send_delta]
  exact (congrArg (Underlying.δ' (post_exact (framed hm) h) n) (compare_derived hm x).symm).trans
    (Underlying.compare_δ (post_exact (framed hm) h) n _).symm

theorem derived_connecting (h : C.ShortExact) (a : M ⟶ C.X₃) :
    derived hm C.X₁ 1 ((Ext.mk₀ a).comp h.extClass (zero_add 1)) =
      SplittingClass.connecting h hm a := by
  apply (Underlying.compare (homSheaf M C.X₁) 1).injective
  rw [compare_derived,send_delta,send_mk]
  exact (Obstruction.compare (post_exact (framed hm) h) (globals M C.X₃ a)).symm

theorem derived_extClass (h : C.ShortExact) (hq : FiniteLocallyFree C.X₃) :
    derived hq C.X₁ 1 h.extClass = SplittingClass.classOf h hq := by
  rw [SplittingClass.classOf, ← derived_connecting,Ext.mk₀_id_comp]

end ANNS.ChapterII.Ringed.HomExt
