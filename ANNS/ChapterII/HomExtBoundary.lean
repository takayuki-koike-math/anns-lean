module

public import ANNS.ChapterII.HomExtMap

/-! # ANNS II.3.47, II.3.61, II.3.108. Evaluation is compatible with Yoneda composition and boundary maps. -/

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

theorem send_map (f : N ⟶ P) (x : Ext.{u} M N n) :
    send hm P n (x.comp (Ext.mk₀ f) (add_zero n)) =
      Sheaf.H.map ((F M).map f) n (send hm N n x) := by
  obtain ⟨l,r⟩ := exact hm
  change (origin M).comp (Ext.mapExactFunctor (F M)
    (x.comp (Ext.mk₀ f) (add_zero n))) (zero_add n) = _
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀,← Ext.comp_assoc_of_third_deg_zero]
  rfl

theorem send_delta (h : C.ShortExact) (x : Ext.{u} M C.X₃ n) :
    send hm C.X₁ (n+1) (x.comp h.extClass rfl) =
      Underlying.δ' (post_exact (framed hm) h) n (send hm C.X₃ n x) := by
  obtain ⟨l,r⟩ := exact hm
  change (origin M).comp (Ext.mapExactFunctor (F M) (x.comp h.extClass rfl))
    (zero_add (n+1)) = _
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega : 0+n+1=n+1)]
  rfl

abbrev atTop (M N : Modules.Mod X) :=
  Sheaf.H.equiv₀.{u} ((F M).obj N) (isTerminalTop (α := Opens X))

theorem send_mk (f : M ⟶ N) :
    send hm N 0 (Ext.mk₀ f) = (atTop M N).symm (globals M N f) := by
  obtain ⟨l,r⟩ := exact hm
  change (origin M).comp (Ext.mapExactFunctor (F M) (Ext.mk₀ f)) (zero_add 0) = _
  rw [Ext.mapExactFunctor_mk₀]
  change Sheaf.H.map ((F M).map f) 0 (origin M) = _
  exact (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens X))
    ((F M).map f) (globals M M (𝟙 M))).trans
    (congrArg (atTop M N).symm (congrArg (globals M N) (Category.id_comp f)))

end ANNS.ChapterII.Ringed.HomExt
