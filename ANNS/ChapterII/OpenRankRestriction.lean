module

public import ANNS.ChapterII.RankDescentLevel
public import ANNS.ChapterII.IntrinsicRestriction

/-! # ANNS II.3.103. Restriction to an open subspace, allowing an isomorphism of coefficient sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.OpenRank

open SheafModules.CompactMV.Intrinsic (ambient inc onRing)
open Modules hiding ambient inc
open Descent Descent.Frame RankDescent
universe u
variable {X : RingedSpace.{u}} {W U T D : Opens X}
    {G : (TopCat.of W).Sheaf CommRingCat.{u}}
    {M N : Modules.Mod X} {r s : ℕ}

abbrev subspace {S : TopCat.{u}} (G : S.Sheaf CommRingCat.{u}) := definition_3_89 S G

variable (a : onRing (ring X) W ≅ ring (subspace G))
    {P Q L : Opens W}

def restrict : Modules.Mod X ⥤ Modules.Mod (subspace G) :=
  SheafOfModules.pushforward (F := ambient W) (R := ring X) a.inv

abbrev out (P : Opens W) := (ambient W).obj P

def translate (P : Opens W) : R X (out P) ≃+* R (subspace G) P where
  toFun := (a.hom.hom.app (op P)).hom
  invFun := (a.inv.hom.app (op P)).hom
  left_inv z := congrArg (fun f ↦ f.hom.app (op P) z) a.hom_inv_id
  right_inv z := congrArg (fun f ↦ f.hom.app (op P) z) a.inv_hom_id
  map_add' := map_add _
  map_mul' := map_mul _

abbrev liftLE (h : Q ≤ P) : out Q ≤ out P := ((ambient W).map (homOfLE h)).le

theorem translate_res (h : Q ≤ P) (z : R X (out P)) :
    translate a Q (resR (liftLE h) z) = resR (X := subspace G) h (translate a P z) :=
  ConcreteCategory.congr_hom (a.hom.hom.naturality (homOfLE h).op) z

abbrev inside (W : Opens X) (U : Opens X) : Opens W := (Opens.map (inc W)).obj U

theorem out_le (h : P ≤ inside W U) : out P ≤ U := by
  rintro _ ⟨x,hx,rfl⟩
  exact h hx

theorem out_mem {x : W} (h : x ∈ P) : x.val ∈ out P := ⟨x,h,rfl⟩

theorem inside_out (P : Opens W) : inside W (out P) = P := by
  ext x
  change x.val ∈ out P ↔ _
  refine ⟨?_,out_mem⟩
  rintro ⟨y,hy,h⟩
  exact (show y = x from Subtype.ext h) ▸ hy

end ANNS.ChapterII.Ringed.OpenRank
