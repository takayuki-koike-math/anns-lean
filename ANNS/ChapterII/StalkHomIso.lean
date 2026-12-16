module

public import ANNS.ChapterII.StalkHomOnBasis

/-! # ANNS II.3.103–104. The stalk of Hom for finite locally free source and arbitrary target. -/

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

variable {I : Type u} [Fintype I] (e : InternalHom.Chart M U I) (hu : x ∈ U)
    (N : Modules.Mod X)

include e hu in
theorem inj : Function.Injective (action M N x) := by
  intro u v
  obtain ⟨W,hw,a,b,rfl,rfl⟩ := two u v
  let k : W ⊓ U ≤ U := inf_le_right
  let l : W ⊓ U ≤ W := inf_le_left
  have hy : x ∈ W ⊓ U := ⟨hw,hu⟩
  rw [← germ_res l a hy,← germ_res l b hy]
  intro h
  have hh (i : I) : germ N hy (e.read k N (resM l a) i) =
      germ N hy (e.read k N (resM l b) i) :=
    (action_basis e hu N k hy _ i).symm.trans ((DFunLike.congr_fun h _).trans
      (action_basis e hu N k hy _ i))
  obtain ⟨D,m,hd,he⟩ := common_eq hy _ _ hh
  have hx : resM m (resM l a) = resM m (resM l b) := by
    apply (e.read (m.trans k) N).injective
    funext i
    exact (e.read_res k m _ i).trans ((he i).trans (e.read_res k m _ i).symm)
  rw [← germ_res m (resM l a) hd,← germ_res m (resM l b) hd,hx]

def chartEquiv (e : InternalHom.Chart M U I) (hu : x ∈ U) :
    stalk (homSheaf M N) x ≃ₗ[X.presheaf.stalk x]
      (stalk M x →ₗ[X.presheaf.stalk x] stalk N x) :=
  LinearEquiv.ofBijective (action M N x) ⟨inj e hu N,surj e hu N⟩

theorem bijective (h : FiniteLocallyFree M) (x : X) :
    Function.Bijective (action M N x) := by
  obtain ⟨U,hu,I,hI,⟨e⟩⟩ := InternalHom.framed h x
  let := Fintype.ofFinite I
  exact ⟨inj e hu N,surj e hu N⟩

def homEquiv (h : FiniteLocallyFree M) (N : Modules.Mod X) (x : X) :
    stalk (homSheaf M N) x ≃ₗ[X.presheaf.stalk x]
      (stalk M x →ₗ[X.presheaf.stalk x] stalk N x) :=
  LinearEquiv.ofBijective (action M N x) (bijective N h x)

theorem homEquiv_germ (h : FiniteLocallyFree M) (hu : x ∈ U)
    (f : sec (homSheaf M N) U) (a : sec M U) :
    homEquiv h N x (germ _ hu f) (germ M hu a) = germ N hu (atOpen f le_rfl a) :=
  action_germ hu f a

end ANNS.ChapterII.Ringed.StalkHom
