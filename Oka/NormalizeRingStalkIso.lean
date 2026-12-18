module

public import Oka.NormalizeImageFactor

/-! Functoriality of actual ring stalks for an isomorphism of sheaves of rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

variable {R S T : TopCat.Sheaf RingCat.{0} (TopCat.of X)}

def atRingStalk (i : R ⟶ S) (p : X) : stalk R p →+* stalk S p :=
  ((TopCat.Presheaf.stalkFunctor RingCat.{0} (X := TopCat.of X) p).map i.hom).hom

theorem atRingStalk_germ (i : R ⟶ S) (h : p ∈ U) (s : Coeff R U) :
    atRingStalk i p (germ R h s) = germ S h (i.hom.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U p h i.hom s

theorem atRingStalk_comp (i : R ⟶ S) (l : S ⟶ T) (x : stalk R p) :
    atRingStalk l p (atRingStalk i p x) = atRingStalk (i ≫ l) p x := by
  obtain ⟨V,_,h,s,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens X) from trivial)
  rw [atRingStalk_germ,atRingStalk_germ,atRingStalk_germ]
  rfl

theorem atRingStalk_id (x : stalk R p) : atRingStalk (𝟙 R) p x = x := by
  obtain ⟨V,_,h,s,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens X) from trivial)
  rw [atRingStalk_germ]
  rfl

def atRingIso (i : R ≅ S) (p : X) : stalk R p ≃+* stalk S p where
  toFun := atRingStalk i.hom p
  invFun := atRingStalk i.inv p
  left_inv x := by rw [atRingStalk_comp,i.hom_inv_id,atRingStalk_id]
  right_inv x := by rw [atRingStalk_comp,i.inv_hom_id,atRingStalk_id]
  map_add' := map_add _
  map_mul' := map_mul _
end Oka.Grauert.Normalize
