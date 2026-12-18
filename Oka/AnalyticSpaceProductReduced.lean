module

public import Oka.AnalyticSpaceTerminal
public import Oka.AnalyticPairUniversal

/-! The analytic product of reduced spaces represents pairs from arbitrary analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ReducedProduct
variable {X Y Z W : AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}
variable [T2Space U] [LocallyCompactSpace U] [SecondCountableTopology U]
variable [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
variable (a : Atlas A) (b : Atlas B)

abbrev space := ofReduced (Cartesian.atlas a b)
def left : space a b ⟶ ofReduced a := ofMap (Cartesian.atlas a b) a (fstMap a b)
def right : space a b ⟶ ofReduced b := ofMap (Cartesian.atlas a b) b (sndMap a b)

variable (f : W ⟶ ofReduced a) (g : W ⟶ ofReduced b)

def pair : W ⟶ space a b where
  base := pairArrow f.base g.base
  hol := pairMap a b W.atlas f.hol g.hol
  lift := AnalyticPair.lift a b f.lift g.lift W.atlas W.presented f.linear g.linear
  linear := AnalyticPair.lift_preserves a b f.lift g.lift W.atlas W.presented f.linear g.linear

theorem projects (w : W) : AnalyticPair.Extends a b f.lift g.lift w ((pair a b f g).stalkMap w) :=
  AnalyticPair.lift_projects a b f.lift g.lift W.atlas W.presented f.linear g.linear w

theorem pair_left : pair a b f g ≫ left a b = f := by
  refine ext_at (fun _ => rfl) ?_
  intro w
  exact RingHom.ext fun s => (comp_stalk (pair a b f g) (left a b) w s).trans ((projects a b f g w).1 s)

theorem pair_right : pair a b f g ≫ right a b = g := by
  refine ext_at (fun _ => rfl) ?_
  intro w
  exact RingHom.ext fun s => (comp_stalk (pair a b f g) (right a b) w s).trans ((projects a b f g w).2 s)

theorem unique (i : W ⟶ space a b) (h : i ≫ left a b = f) (k : i ≫ right a b = g) :
    i = pair a b f g := by
  have e (w : W) : i.base w = (pair a b f g).base w := Prod.ext (base_apply h w) (base_apply k w)
  apply ext_at e
  intro w
  apply AnalyticPair.unique a b f.lift g.lift W.atlas _ (projects a b f g w)
  constructor
  · intro s
    have u : (i ≫ left a b).base w = f.base w := base_apply h w
    exact (at_comp i (left a b) w (e w) rfl u s).symm.trans
      (DFunLike.congr_fun (at_equal h w u rfl) s)
  intro s
  have u : (i ≫ right a b).base w = g.base w := base_apply k w
  exact (at_comp i (right a b) w (e w) rfl u s).symm.trans
    (DFunLike.congr_fun (at_equal k w u rfl) s)

def limit : IsLimit (BinaryFan.mk (left a b) (right a b)) :=
  BinaryFan.isLimitMk (fun s => pair a b s.fst s.snd)
    (fun _ => pair_left a b _ _) (fun _ => pair_right a b _ _)
    (fun _ => unique a b _ _)

theorem product : IsProduct (left a b) (right a b) := product_of_limit (limit a b)
end ReducedProduct
end Oka.Grauert.AnalyticSpace
