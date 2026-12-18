module

public import Oka.CohomologyPullClosed
public import Oka.SquareDerivedStalk

/-! Evaluate the adjoint morphism on a section pulled from an ambient open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AbOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport CohomologyPull
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F F₁ F₂ : AbSheaf Y} {G G₁ G₂ : AbSheaf X}
variable (v : F ⟶ (directAb i).obj G) {U V : Opens Y}

abbrev adjoint : (inverseImage i).obj F ⟶ G :=
  ((adjunction i).homEquiv F G).symm v

theorem unit_adj :
    (adjunction i).unit.app F ≫ (directAb i).map (adjoint i v) = v :=
  ((adjunction i).homEquiv F G).apply_symm_apply v

theorem adjoint_ext {u w : (inverseImage i).obj F ⟶ G}
    (e : (adjunction i).unit.app F ≫ (directAb i).map u =
      (adjunction i).unit.app F ≫ (directAb i).map w) : u = w :=
  ((adjunction i).homEquiv F G).injective e

@[reassoc]
theorem unit_natural (a : F ⟶ F₁) :
    (adjunction i).unit.app F ≫ (directAb i).map ((inverseImage i).map a) =
      a ≫ (adjunction i).unit.app F₁ :=
  ((adjunction i).unit.naturality a).symm

theorem adjoint_natural (a : F ⟶ F₁) (b : G ⟶ G₁) (w : F₁ ⟶ (directAb i).obj G₁)
    (e : a ≫ w = v ≫ (directAb i).map b) :
    (inverseImage i).map a ≫ adjoint i w = adjoint i v ≫ b := by
  apply adjoint_ext
  rw [Functor.map_comp,Functor.map_comp,unit_natural_assoc i a,unit_adj i w,← Category.assoc,unit_adj i v,e]

abbrev unitAt (F : AbSheaf Y) (U : Opens Y) :
    ASec F U →+ ASec ((inverseImage i).obj F) (pre i U) :=
  aa ((adjunction i).unit.app F) U

theorem evaluate (s : ASec F U) :
    aa (adjoint i v) (pre i U) (unitAt i F U s) = aa v U s :=
  ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app (op U)) (unit_adj i v)) s
end Oka.Grauert.AbOver
