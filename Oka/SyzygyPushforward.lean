module

public import Oka.SyzygyHomology
public import Oka.PointQuotient

/-! Naturality of the identification of derived direct images with homology sheaves and of representatives over the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Canonical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Serre Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (a : M ⟶ N) (I : InjectiveResolution M) (J : InjectiveResolution N)
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {p : Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)


open HomologicalComplex InjectiveResolution

abbrev scMap (q : ℕ) : Cech.sc σ I q ⟶ Cech.sc σ J q :=
  (shortComplexFunctor' _ (ComplexShape.up ℕ) (q-1) q (q+1)).map
    (((direct σ).mapHomologicalComplex _).map (desc a J I))

theorem iso_natural (q : ℕ) :
    ((direct σ).rightDerived q).map a ≫ (Cech.iso σ J q).hom =
      (Cech.iso σ I q).hom ≫ ShortComplex.homologyMap (scMap a I J σ q) := by
  unfold Cech.iso compareHomology
  rw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,Horseshoe.desc_natural,
    Category.assoc,homology_natural,Category.assoc]

theorem π_natural (q : ℕ) :
    Cech.π σ I q ≫ ShortComplex.homologyMap (scMap a I J σ q) =
      (direct σ).map (syzMap a I J q) ≫ Cech.π σ J q := by
  apply lift_natural
  change (direct σ).map (inc I q) ≫ (direct σ).map ((desc a J I).f q) =
    (direct σ).map (syzMap a I J q) ≫ (direct σ).map (inc J q)
  rw [← Functor.map_comp,← Functor.map_comp,syzMap_inc]

theorem point_natural (q : ℕ) (x : Sec (syz I q) ⊤) :
    action (ShortComplex.homologyMap (scMap a I J σ q)) ⊤ (pointClass σ I q x) =
      pointClass σ J q (action (syzMap a I J q) ⊤ x) := by
  let y := (topSec σ _).symm x
  change action _ ⊤ (action (Cech.π σ I q) ⊤ y) = _
  rw [action_comp,π_natural,← action_comp]
  rfl

end Oka.Grauert.Canonical
