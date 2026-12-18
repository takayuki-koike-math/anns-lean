module

public import Oka.AnalyticSpacePatchPair

/-! Existence of binary products in the category of complex analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}
variable {i j : X × Z}

variable (f : W ⟶ X) (g : W ⟶ Z)

def pair := (pairing f g).exists.choose

theorem pair_left : pair f g ≫ left X Z = f := (pairing f g).exists.choose_spec.1
theorem pair_right : pair f g ≫ right X Z = g := (pairing f g).exists.choose_spec.2

theorem pair_base (w : W) : (pair f g).base w = (f.base w,g.base w) :=
  (base_pair ((pair f g).base w)).symm.trans
    (Prod.ext (base_apply (pair_left f g) w) (base_apply (pair_right f g) w))

theorem pair_comp (a : Y ⟶ W) : a ≫ pair f g = pair (a ≫ f) (a ≫ g) := by
  apply jointly_monic
  · rw [Category.assoc,pair_left,pair_left]
  rw [Category.assoc,pair_right,pair_right]

def limit (X Z : AnalyticSpace) : IsLimit (BinaryFan.mk (left X Z) (right X Z)) :=
  BinaryFan.isLimitMk (fun s => pair s.fst s.snd)
    (fun _ => pair_left _ _) (fun _ => pair_right _ _)
    (fun _ _ a b => jointly_monic (a.trans (pair_left _ _).symm) (b.trans (pair_right _ _).symm))

theorem product (X Z : AnalyticSpace) : IsProduct (left X Z) (right X Z) :=
  product_of_limit (limit X Z)

theorem admits (X Z : AnalyticSpace) : AdmitsProduct X Z := ⟨_,_,_,product X Z⟩
theorem binary (X Z : AnalyticSpace) : HasBinaryProduct X Z := (admits X Z).has
end ProductPatch
end Oka.Grauert.AnalyticSpace
