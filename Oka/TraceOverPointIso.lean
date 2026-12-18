module

public import Oka.AbPointBasic
public import Oka.TraceOverStalkNaturality

/-! Transporting a stalk and its endomorphisms along an inducing map. -/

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

open TopCat.Presheaf
variable (t : Topology.IsInducing i) (x : X)

def directEquiv (G : AbSheaf X) : AbPoint.V (i x) ((directAb i).obj G) ≃+ AbPoint.V x G :=
  let _ := stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat t G.obj x
  AddEquiv.ofBijective (stalkPushforward AddCommGrpCat i G.obj x).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)

theorem at_point (z : AbPoint.V (i x) F) :
    directEquiv i t x G (AbPoint.map (i x) v z) = point i v x z := rfl

theorem direct_germ (h : i x ∈ U) (s : ASec G (pre i U)) :
    directEquiv i t x G (germ ((directAb i).obj G).obj U (i x) h s) =
      germ G.obj (pre i U) x h s :=
  ConcreteCategory.congr_hom (stalkPushforward_germ AddCommGrpCat i G.obj U x h) s

theorem direct_natural (a : G ⟶ G₁) (z : AbPoint.V (i x) ((directAb i).obj G)) :
    directEquiv i t x G₁ (AbPoint.map (i x) ((directAb i).map a) z) =
      AbPoint.map x a (directEquiv i t x G z) := by
  obtain ⟨V,h,s,rfl⟩ := exists_germ_eq ((directAb i).obj G).obj z
  rw [AbPoint.germ_map,direct_germ,direct_germ,AbPoint.germ_map]
  rfl
end Oka.Grauert.TraceOver
