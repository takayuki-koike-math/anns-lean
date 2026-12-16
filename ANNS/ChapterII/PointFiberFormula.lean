module

public import ANNS.ChapterII.PointFiberPullback

/-! # ANNS II.3.98, II.3.107, II.3.110. Pull a residue class back by the unit on sections and verify naturality. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
attribute [local instance] fiberModule
variable {S T : LocRingSpC} (g : S ⟶ T) (x : S.space)
    {U : Opens T.space} {M N : Modules.Mod T.space.toRingedSpace}

abbrev readSky {S : LocRingSpC} (x : S.space) (A : ModuleCat.{0} ℂ) {V : Opens S.space}
    (v : sec ((sky x).obj A) V) (h : x ∈ V) : A :=
  Sky.read x ((restrict S x).obj A) v h

theorem unit_germ {S : LocRingSpC} {x : S.space} {M : Modules.Mod S.space.toRingedSpace}
    {U : Opens S.space} (h : x ∈ U) (z : sec M U) :
    readSky x ((functor x).obj M) (((adjunction x).unit.app M).val.app (op U) z) h =
      Submodule.Quotient.mk (germ M h z) := by
  let := scalarAlgebra x
  change (tensorLinear x M).symm ((1 : ℂ) ⊗ₜ[S.space.presheaf.stalk x] germ M h z) = _
  exact (tensorLinear x M).symm_apply_eq.mpr (tensorLinear_mk x _).symm

theorem read_left (h : g.val.base x ∈ U) (a : sec M U) {A : ModuleCat.{0} ℂ}
    (l : (functor (g.val.base x)).obj M ⟶ A) :
    readSky x A (V := PullbackStalk.preimage g.val.toShHom U)
      ((((adjunction (g.val.base x)).unit.app M ≫ (sky (g.val.base x)).map l) ≫
        (rightIso g x).hom.app A).val.app (op U) a) h =
      l (Submodule.Quotient.mk (germ M h a)) := by
  rw [← unit_germ (x := g.val.base x) h a]
  rfl

theorem read_right (h : g.val.base x ∈ U) (a : sec M U) :
    readSky x ((functor x).obj ((inverse g.val.toShHom).obj M))
      (V := PullbackStalk.preimage g.val.toShHom U)
      (((atPullback g x).unit.app M).val.app (op U) a) h =
      Submodule.Quotient.mk
        (germ ((inverse g.val.toShHom).obj M)
          (show x ∈ PullbackStalk.preimage g.val.toShHom U from h)
          (PullbackStalk.pullSection g.val.toShHom M U a)) := by
  rw [← unit_germ (x := x)]
  rfl

variable (M) in
theorem pullback_hom :
    (((adjunction (g.val.base x)).unit.app M ≫ (sky (g.val.base x)).map
      ((pullbackIso g x).hom.app M)) ≫
        (rightIso g x).hom.app ((functor x).obj ((inverse g.val.toShHom).obj M))) =
      (atPullback g x).unit.app M := by
  have he := Adjunction.homEquiv_leftAdjointUniq_hom_app (atBase g x) (atPullback g x) M
  rw [atBase,Adjunction.homEquiv_ofNatIsoRight_apply,Adjunction.homEquiv_unit] at he
  exact he

theorem pullbackLinear_germ (h : g.val.base x ∈ U) (a : sec M U) :
    pullbackLinear g x M (Submodule.Quotient.mk (germ M h a)) =
      Submodule.Quotient.mk
        (germ ((inverse g.val.toShHom).obj M)
          (show x ∈ PullbackStalk.preimage g.val.toShHom U from h)
          (PullbackStalk.pullSection g.val.toShHom M U a)) := by
  let A := (functor x).obj ((inverse g.val.toShHom).obj M)
  have hh := congrArg (fun u : M ⟶ pushed g x A ↦ readSky x A
    (V := PullbackStalk.preimage g.val.toShHom U) (u.val.app (op U) a) h) (pullback_hom g x M)
  exact (read_left g x h a ((pullbackIso g x).hom.app M)).symm.trans (hh.trans (read_right g x h a))

theorem pullbackLinear_natural (a : M ⟶ N) (z : fiber T (g.val.base x) M) :
    pullbackLinear g x N (fiberMap (g.val.base x) a z) =
      fiberMap x ((inverse g.val.toShHom).map a) (pullbackLinear g x M z) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨V,_,hv,v,rfl⟩ := rep (show g.val.base x ∈ (⊤ : Opens T.space) from True.intro) z
  rw [fiberMap_germ,pullbackLinear_germ,pullbackLinear_germ,fiberMap_germ,
    PullbackStalk.pullSection_natural]

end ANNS.ChapterII.Ringed.PointFiber
