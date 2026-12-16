module

public import ANNS.ChapterII.StalkHomOnBasis
public import ANNS.ChapterII.InternalHomCoordinates

/-! # ANNS II.3.103–104. Germ coordinates for a section basis agree with its local trivialization. -/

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

variable {I : Type u} [Finite I] (e : InternalHom.Chart M U I) (hu : x ∈ U)

theorem coeff (k : V ≤ U) (a : sec M V) (i : I) :
    coords e.trivialization k a i = e.coord k a i :=
  (coords_apply e.trivialization k a i).trans (e.toPi_apply (op (Over.mk (homOfLE k))) a i)

def germBasis : Module.Basis I (X.presheaf.stalk x) (stalk M x) :=
  basis e.trivialization hu

theorem coord_germ (k : V ≤ U) (hv : x ∈ V) (a : sec M V) (i : I) :
    stalkEquiv e.trivialization hu (germ M hv a) i = germR hv (e.coord k a i) := by
  rw [germ_formula e.trivialization hu k,coeff]

theorem germBasis_apply (i : I) : germBasis e hu i = vector e hu i := by
  classical
  let := Fintype.ofFinite I
  apply (stalkEquiv e.trivialization hu).injective
  funext j
  rw [germBasis,basis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,
    vector,coord_germ e hu le_rfl,e.coord_basis]
  by_cases h : i = j
  · subst j
    simp
  · simp [Ne.symm h,Pi.basisFun_apply]

theorem germBasis_repr (k : V ≤ U) (hv : x ∈ V) (a : sec M V) (i : I) :
    (germBasis e hu).repr (germ M hv a) i = germR hv (e.coord k a i) := by
  let := Fintype.ofFinite I
  change (Pi.basisFun (X.presheaf.stalk x) I).repr
    (stalkEquiv e.trivialization hu (germ M hv a)) i = _
  rw [Pi.basisFun_repr,coord_germ e hu k]

end ANNS.ChapterII.Ringed.StalkHom
