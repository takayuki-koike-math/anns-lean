module

public import ANNS.ChapterII.TensorStalkSheafification

/-! # ANNS after II.3.104, Stacks 01CB. Simultaneous representatives and independence of the germ of a pure tensor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}

theorem two (a : stalk M x) (b : stalk N x) :
    ∃ (U : Opens X) (hu : x ∈ U) (s : sec M U) (t : sec N U),
      germ M hu s = a ∧ germ N hu t = b := by
  obtain ⟨T,_,ht,s,rfl⟩ := rep (show x ∈ (⊤ : Opens X) from trivial) a
  obtain ⟨U,h,hu,t,rfl⟩ := rep ht b
  exact ⟨U,hu,resM h s,t,germ_res h s hu,rfl⟩

theorem three (a : stalk M x) (b : stalk N x) (c : stalk P x) :
    ∃ (U : Opens X) (hu : x ∈ U) (s : sec M U) (t : sec N U) (v : sec P U),
      germ M hu s = a ∧ germ N hu t = b ∧ germ P hu v = c := by
  obtain ⟨T,ht,s,t,rfl,rfl⟩ := two a b
  obtain ⟨U,h,hu,v,rfl⟩ := rep ht c
  exact ⟨U,hu,resM h s,resM h t,v,germ_res h s hu,germ_res h t hu,rfl⟩

theorem scalar (r : X.presheaf.stalk x) (a : stalk M x) (b : stalk N x) :
    ∃ (U : Opens X) (hu : x ∈ U) (l : R X U) (s : sec M U) (t : sec N U),
      germR hu l = r ∧ germ M hu s = a ∧ germ N hu t = b := by
  obtain ⟨T,ht,s,t,rfl,rfl⟩ := two a b
  obtain ⟨U,h,hu,l,rfl⟩ := X.presheaf.exists_le_germ_eq r ht
  exact ⟨U,hu,l,resM h s,resM h t,rfl,germ_res h s hu,germ_res h t hu⟩

theorem equal_after (hu : x ∈ U) (hv : x ∈ V) (a : sec M U) (b : sec M V)
    (he : germ M hu a = germ M hv b) :
    ∃ T : Opens X, x ∈ T ∧ ∃ (h : T ≤ U) (k : T ≤ V), resM h a = resM k b := by
  obtain ⟨T,ht,h,k,e⟩ := TopCat.Presheaf.germ_eq (X := X.carrier) M.val.presheaf x hu hv a b he
  exact ⟨T,ht,h.le,k.le,e⟩

theorem germ_pure_eq (hu : x ∈ U) (hv : x ∈ V) (a : sec M U) (b : sec N U)
    (c : sec M V) (d : sec N V) (ha : germ M hu a = germ M hv c) (hb : germ N hu b = germ N hv d) :
    germ ((Modules.tensor N).obj M) hu (pureTensor a b) =
      germ ((Modules.tensor N).obj M) hv (pureTensor c d) := by
  obtain ⟨T,ht,k,l,he⟩ := equal_after hu hv a c ha
  obtain ⟨W,hw,m,n,hf⟩ := equal_after hu hv b d hb
  let p : T ⊓ W ≤ T := inf_le_left
  let q : T ⊓ W ≤ W := inf_le_right
  have hy : x ∈ T ⊓ W := ⟨ht,hw⟩
  have h₁ := congrArg (resM p) he
  have h₂ := congrArg (resM q) hf
  rw [res_comp,res_comp] at h₁ h₂
  rw [← germ_res (p.trans k) _ hy,← germ_res (p.trans l) (pureTensor c d) hy,
    pureTensor_res,pureTensor_res,h₁,h₂]

theorem exists_couple (a : stalk M x) (b : stalk N x) :
    ∃ y : stalk ((Modules.tensor N).obj M) x,
      ∀ {U : Opens X} (hu : x ∈ U) (s : sec M U) (t : sec N U),
        germ M hu s = a → germ N hu t = b → y = germ ((Modules.tensor N).obj M) hu (pureTensor s t) := by
  obtain ⟨T,ht,s,t,rfl,rfl⟩ := two a b
  exact ⟨germ _ ht (pureTensor s t),fun hu c d hc hd ↦ germ_pure_eq ht hu s t c d hc.symm hd.symm⟩

def couple (a : stalk M x) (b : stalk N x) := (exists_couple a b).choose

theorem couple_germ (hu : x ∈ U) (a : sec M U) (b : sec N U) :
    couple (germ M hu a) (germ N hu b) =
      germ ((Modules.tensor N).obj M) hu (pureTensor a b) :=
  (exists_couple _ _).choose_spec hu a b rfl rfl

end ANNS.ChapterII.Ringed.TensorStalk
