module

public import Oka.SyzygyPushforward
public import Oka.GrauertDegreeZero

/-! Naturality of the zeroth derived comparison for direct image. -/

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


theorem zeroth_natural :
    (zeroth σ M).inv ≫ ((direct σ).rightDerived 0).map a =
      (direct σ).map a ≫ (zeroth σ N).inv := by
  let P := injectiveResolution M
  let Q := injectiveResolution N
  change (Cech.π σ P 0 ≫ (Cech.iso σ P 0).inv) ≫ ((direct σ).rightDerived 0).map a =
    (direct σ).map a ≫ Cech.π σ Q 0 ≫ (Cech.iso σ Q 0).inv
  rw [← cancel_mono (Cech.iso σ Q 0).hom,Category.assoc,iso_natural,
    Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
    Iso.inv_hom_id,Category.comp_id,π_natural]
  rfl

theorem zeroth_mono (hm : Mono ((direct σ).map a)) :
    Mono (((direct σ).rightDerived 0).map a) := by
  have he : ((direct σ).rightDerived 0).map a ≫ (zeroth σ N).hom =
      (zeroth σ M).hom ≫ (direct σ).map a := by
    rw [← cancel_epi (zeroth σ M).inv,← Category.assoc,zeroth_natural,Category.assoc,
      Iso.inv_hom_id,Category.comp_id,Iso.inv_hom_id_assoc]
  have : Mono (((direct σ).rightDerived 0).map a ≫ (zeroth σ N).hom) := by
    rw [he]
    infer_instance
  exact mono_of_mono (((direct σ).rightDerived 0).map a) (zeroth σ N).hom

end Oka.Grauert.Canonical
