module

public import ANNS.ChapterII.HomExtDerived

/-! # ANNS II.3.47, II.3.61, II.3.108. Naturality in the finite locally free source. -/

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

variable (hl : FiniteLocallyFree L) (f : L ⟶ M)

theorem send_pre (x : Ext.{u} M N n) :
    send hl N n ((Ext.mk₀ f).comp x (zero_add n)) =
      Sheaf.H.map ((Underlying.forgetAb (ring X)).map (pre f N)) n (send hm N n x) := by
  induction n generalizing N with
  | zero =>
    obtain ⟨a,rfl⟩ := (Ext.mk₀_bijective M N).2 x
    rw [Ext.mk₀_comp_mk₀,send_mk,send_mk]
    exact (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens X))
      ((Underlying.forgetAb (ring X)).map (pre f N)) (globals M N a)).symm
  | succ n ih =>
    let S := Underlying.sequence N
    have h : S.ShortExact := Underlying.short _
    obtain ⟨z,rfl⟩ := Ext.covariant_sequence_exact₁ M h x (Ext.eq_zero_of_injective _) rfl
    rw [← Ext.comp_assoc _ z h.extClass (zero_add n) rfl
      (by omega : 0+n+1=n+1)]
    refine (send_delta hl h ((Ext.mk₀ f).comp z (zero_add n))).trans ?_
    rw [ih]
    refine Eq.trans ?_ (congrArg (Sheaf.H.map
      ((Underlying.forgetAb (ring X)).map (pre f N)) (n+1)) (send_delta hm h z).symm)
    exact (Underlying.Level.δ'_natural (post_exact (framed hm) h)
      (post_exact (framed hl) h) (S.mapNatTrans (SplittingClass.preNat f))
        (send hm S.X₃ n z)).symm

theorem derived_pre (x : Ext.{u} M N n) :
    derived hl N n ((Ext.mk₀ f).comp x (zero_add n)) =
      (Underlying.D (ring X) n).map (pre f N) (derived hm N n x) := by
  apply (Underlying.compare (homSheaf L N) n).injective
  rw [compare_derived,Underlying.compare_natural,compare_derived,send_pre hm hl]

end ANNS.ChapterII.Ringed.HomExt
