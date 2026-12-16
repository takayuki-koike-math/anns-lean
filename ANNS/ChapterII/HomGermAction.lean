module

public import ANNS.ChapterII.StalkHomIso
public import ANNS.ChapterII.TensorStalkPoint

/-! # ANNS II.3.103 and II.3.108. Composition of arbitrary local morphisms, calculated on stalks. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.HomGerm

open Modules Descent Descent.Frame Twist.LocalCoordinates TensorStalk
open InternalHom (homSheaf atOpen compose ofHom)
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V D T : Opens X} {M N P : Modules.Mod X} {x : X}


def value (a : sec (homSheaf M N) U) (hx : x ∈ U) :
    stalk M x →ₗ[X.presheaf.stalk x] stalk N x :=
  StalkHom.action M N x (germ _ hx a)

theorem value_res (a : sec (homSheaf M N) U) (k : V ≤ U) (hv : x ∈ V) :
    value (resM k a) hv = value a (k hv) := by
  rw [value,germ_res,value]

theorem value_germ (a : sec (homSheaf M N) U) (k : V ≤ U) (hv : x ∈ V) (s : sec M V) :
    value a (k hv) (germ M hv s) = germ N hv (atOpen a k s) := by
  rw [← value_res a k hv]
  exact StalkHom.action_germ hv (resM k a) s

theorem global (a : M ⟶ N) (hx : x ∈ U) :
    value (M := M) (N := N) (ofHom a U) hx = pointMap x a :=
  StalkHom.action_global a hx

theorem identity (M : Modules.Mod X) (hx : x ∈ U) :
    value (M := M) (N := M) (ofHom (𝟙 M) U) hx = LinearMap.id := by
  rw [global]
  exact LinearMap.ext pointMap_id

theorem comp (a : sec (homSheaf M N) U) (b : sec (homSheaf N P) U) (hx : x ∈ U) :
    value (M := M) (N := P) (compose a b) hx = (value b hx).comp (value a hx) := by
  apply LinearMap.ext
  intro z
  obtain ⟨T,k,ht,t,rfl⟩ := rep hx z
  rw [LinearMap.comp_apply,value_germ a k ht,value_germ b k ht]
  exact value_germ (compose a b) k ht t

theorem represent (hm : FiniteLocallyFree M) (hx : x ∈ U)
    (g : stalk M x →ₗ[X.presheaf.stalk x] stalk N x) :
    ∃ D ≤ U, ∃ (hd : x ∈ D) (a : sec (homSheaf M N) D), value a hd = g := by
  obtain ⟨u,hu⟩ := (StalkHom.bijective N hm x).2 g
  obtain ⟨D,k,hd,a,rfl⟩ := rep hx u
  exact ⟨D,k,hd,a,hu⟩

end ANNS.ChapterII.Ringed.HomGerm
