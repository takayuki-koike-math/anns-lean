module

public import ANNS.ChapterII.RingedInverseImage
public import ANNS.ChapterII.RingedAdjunction
public import ANNS.ChapterII.RingedSeries
public import ANNS.ChapterII.RingedMaps

/-! # II.3.98. Direct image, inverse image and pullback along a point of a plane domain

We retain an arbitrary point x, so the assertion applies in particular at zero.
The source is the one-point space with the sheaf of complex-valued functions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

open ANNS.HolomorphicGerm Functions Filter Topology
open scoped Manifold Classical

namespace Origin
variable {Ω : Opens ℂ} {x : Ω} {U V : Opens (TopCat.of Ω)}

abbrev onePoint := TopCat.of Unit

abbrev C := Functions.continuous onePoint

def inclusion (x : Ω) : onePoint ⟶ TopCat.of Ω := TopCat.ofHom ⟨fun _ ↦ x,continuous_const⟩

def pointMap (x : Ω) : C.object ⟶ (holomorphic Ω).object :=
  morphism C (holomorphic Ω) (inclusion x) (fun _ _ _ ↦ continuousAt_const)

abbrev ringMap (x : Ω) : C.lrs.toRingedSpace ⟶ (holomorphic Ω).lrs.toRingedSpace :=
  (pointMap x).val.toShHom

abbrev direct (x : Ω) := (TopCat.Sheaf.pushforward CommRingCat (inclusion x)).obj C.sheaf

def evalPoint (W : Opens onePoint) (y : W) : C.ring W ≃+* ℂ where
  toFun s := s.val y
  invFun z := ⟨fun _ ↦ z, C.constant_mem W z (C.const z)⟩
  left_inv s := Subtype.ext (funext (fun t ↦ congrArg s.val (Subsingleton.elim y t)))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def skyscraper (hx : x ∈ U) : (direct x).obj.obj (op U) ≃+* ℂ :=
  evalPoint _ ⟨(),hx⟩

theorem skyscraper_zero (hx : x ∉ U) : Subsingleton ((direct x).obj.obj (op U)) := by
  constructor
  intro s t
  apply Subtype.ext
  funext y
  exact False.elim (hx y.property)

theorem sharp_at_point (hx : x ∈ U) (s : (holomorphic Ω).ring U) :
    skyscraper hx ((pointMap x).val.c.app (op U) s) = s.val ⟨x,hx⟩ := rfl

theorem stalk_evaluation (x : Ω) (a : (holomorphic Ω).presheaf.stalk x) :
    C.eval () ((pointMap x).val.stalkMap () a) =
      ANNS.HolomorphicGerm.value x.val (analyticEquiv x a) := by
  rw [evaluation]
  exact ConcreteCategory.congr_hom
    (Functions.stalk_eval C (holomorphic Ω) (inclusion x) (fun _ _ _ ↦ continuousAt_const) ()) a

abbrev inverseImage (x : Ω) :=
  (TopCat.Sheaf.pullback CommRingCat (inclusion x)).obj (holomorphic Ω).sheaf

def inverseEquiv (x : Ω) :
    (inverseImage x).obj.obj (op ⊤) ≃+* (holomorphic Ω).presheaf.stalk x :=
  (inverseImagePoint (inclusion x) (holomorphic Ω).sheaf ()).commRingCatIsoToRingEquiv

def example_3_98_inverse (x : Ω) : (inverseImage x).obj.obj (op ⊤) ≃+* convergent :=
  (inverseEquiv x).trans (seriesEquiv x)

def example_3_98_pullback (x : Ω) :
    (Modules.inverse (ringMap x)).obj (SheafOfModules.unit (Modules.ring
      (holomorphic Ω).lrs.toRingedSpace)) ≅ SheafOfModules.unit (Modules.ring C.lrs.toRingedSpace) :=
  Modules.pullback_structure (ringMap x)


theorem example_3_98_distinct (x : Ω) : ¬ Nonempty ((inverseImage x).obj.obj (op ⊤) ≃+* C.ring ⊤) := by
  rintro ⟨e⟩
  let k := (analyticEquiv x).symm.trans ((inverseEquiv x).symm.trans (e.trans (evalPoint ⊤ ⟨(),trivial⟩)))
  have he : k (w x.val) ≠ 0 := (map_ne_zero_iff _ k.injective).mpr ((w_irreducible _).ne_zero)
  apply w_not_unit x.val
  simpa using ((isUnit_iff_ne_zero.mpr he).map k.symm)

end Origin
end ANNS.ChapterII.Ringed
