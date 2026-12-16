module

public import ANNS.ChapterII.TensorStalkPoint
public import ANNS.ChapterII.InternalHomUnit
public import ANNS.ChapterII.InternalHomRead

/-! # ANNS II.3.103–104. The germ of a sheaf morphism acts on germs of sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.StalkHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}
 {x : X}
open Twist.LocalCoordinates TensorStalk
open InternalHom (homSheaf dual scalars sections atOpen eval)
attribute [local instance] InternalHom.sectionModule

def applyAt (f : sec (homSheaf M N) U) (s : sec M U) : sec N U := atOpen f le_rfl s

theorem restrict_apply (h : V ≤ U) (f : sec (homSheaf M N) U) (s : sec M U) :
    resM h (applyAt f s) = applyAt (resM h f) (resM h s) :=
  InternalHom.natural f le_rfl h s

theorem germ_apply_eq (hu : x ∈ U) (hv : x ∈ V)
    (f : sec (homSheaf M N) U) (a : sec M U) (g : sec (homSheaf M N) V) (b : sec M V)
    (hf : germ _ hu f = germ _ hv g) (ha : germ M hu a = germ M hv b) :
    germ N hu (applyAt f a) = germ N hv (applyAt g b) := by
  obtain ⟨T,ht,k,l,he⟩ := equal_after hu hv f g hf
  obtain ⟨W,hw,m,n,hb⟩ := equal_after hu hv a b ha
  let p : T ⊓ W ≤ T := inf_le_left
  let q : T ⊓ W ≤ W := inf_le_right
  have hy : x ∈ T ⊓ W := ⟨ht,hw⟩
  have h₁ := congrArg (resM p) he
  have h₂ := congrArg (resM q) hb
  rw [res_comp,res_comp] at h₁ h₂
  rw [← germ_res (p.trans k) _ hy,← germ_res (p.trans l) (applyAt g b) hy,
    restrict_apply,restrict_apply,h₁,h₂]

theorem exists_value (u : stalk (homSheaf M N) x) (v : stalk M x) :
    ∃ y : stalk N x, ∀ {U : Opens X} (hu : x ∈ U) (f : sec (homSheaf M N) U) (a : sec M U),
      germ _ hu f = u → germ M hu a = v → y = germ N hu (applyAt f a) := by
  obtain ⟨U,hu,f,a,rfl,rfl⟩ := two u v
  exact ⟨germ N hu (applyAt f a),fun hv g b hf ha ↦ germ_apply_eq hu hv f a g b hf.symm ha.symm⟩

def value (u : stalk (homSheaf M N) x) (v : stalk M x) := (exists_value u v).choose

theorem value_germ (hu : x ∈ U) (f : sec (homSheaf M N) U) (a : sec M U) :
    value (germ _ hu f) (germ M hu a) = germ N hu (applyAt f a) :=
  (exists_value _ _).choose_spec hu f a rfl rfl

end ANNS.ChapterII.Ringed.StalkHom
