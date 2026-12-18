module

public import Oka.TraceOverModules

/-! The stalk arrow of a morphism over a continuous map and a test over a homeomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport TopCat.Presheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F F₁ F₂ : AbSheaf Y} {G G₁ G₂ : AbSheaf X}
variable (v : F ⟶ (directAb i).obj G) {U V : Opens Y}

def point (x : X) : stalk F.obj (i x) ⟶ stalk G.obj x :=
  (stalkFunctor AddCommGrpCat.{0} (X := TopCat.of Y) (i x)).map v.hom ≫
    stalkPushforward AddCommGrpCat i G.obj x

theorem point_germ (x : X) (h : i x ∈ U) (s : ASec F U) :
    point i v x (germ F.obj U (i x) h s) =
      germ G.obj (pre i U) x h (aa v U s) := by
  unfold point
  refine (congrArg (stalkPushforward AddCommGrpCat i G.obj x) (stalkFunctor_map_germ_apply U (i x) h v.hom s)).trans ?_
  exact ConcreteCategory.congr_hom (stalkPushforward_germ AddCommGrpCat i G.obj U x h) _

theorem iso (t : Topology.IsInducing i) (s : Function.Surjective i)
    (k : ∀ x, Function.Bijective (point i v x)) : IsIso v := by
  have r : ∀ y : Y, IsIso ((stalkFunctor AddCommGrpCat.{0} (X := TopCat.of Y) y).map v.hom) := by
    intro y
    obtain ⟨x,rfl⟩ := s y
    have a := (ConcreteCategory.isIso_iff_bijective (point i v x)).mpr (k x)
    unfold point at a
    have := stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat t G.obj x
    exact IsIso.of_isIso_comp_right _ (stalkPushforward AddCommGrpCat i G.obj x)
  exact isIso_of_stalkFunctor_map_iso v
end Oka.Grauert.TraceOver
