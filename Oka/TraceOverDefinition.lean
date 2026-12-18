module

public import Oka.AbOverExcision

/-! Trace a morphism of abelian sheaves along a continuous map on subsets that map into one another. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F F₁ F₂ : AbSheaf Y} {G G₁ G₂ : AbSheaf X}
variable (v : F ⟶ (directAb i).obj G) {U V : Opens Y}
variable {Z : Set X} {W : Set Y} (t : Set.MapsTo i Z W)

def cut : TopCat.of Z ⟶ TopCat.of W :=
  TopCat.ofHom ⟨fun x => ⟨i x.val,t x.property⟩,
    (i.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩

def along : F ⟶ (directAb (CompactTrace.incl W)).obj
    ((directAb (cut i t)).obj (CompactTrace.inv Z G)) :=
  v ≫ (directAb i).map ((adjunction (CompactTrace.incl Z)).unit.app G)

def move : CompactTrace.inv W F ⟶ (directAb (cut i t)).obj (CompactTrace.inv Z G) :=
  AbOver.adjoint (CompactTrace.incl W) (along i v t)

theorem natural (a : F ⟶ F₁) (b : G ⟶ G₁) (w : F₁ ⟶ (directAb i).obj G₁)
    (e : a ≫ w = v ≫ (directAb i).map b) :
    CompactTrace.map W a ≫ move i w t =
      move i v t ≫ (directAb (cut i t)).map (CompactTrace.map Z b) := by
  apply AbOver.adjoint_natural
  let j := CompactTrace.incl Z
  change a ≫ w ≫ (directAb i).map ((adjunction j).unit.app G₁) =
    (v ≫ (directAb i).map ((adjunction j).unit.app G)) ≫
      (directAb i).map ((directAb j).map ((inverseImage j).map b))
  rw [← Category.assoc,e,Category.assoc,Category.assoc,← Functor.map_comp,
    ← Functor.map_comp,AbOver.unit_natural j b]
end Oka.Grauert.TraceOver
