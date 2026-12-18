module

public import Oka.LerayBoundaryBlock

/-! The connecting morphism in the derived direct image on any syzygy representative. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LerayBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution Canonical CategoryTheory.Category
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
variable {I : InjectiveResolution C.X₁} {J : InjectiveResolution C.X₃}
variable (T : Horseshoe.Twist C I J)
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

open Horseshoe

theorem classes (q : ℕ) :
    (Cech.π σ J q ≫ (compareHomology (Cech.K σ J) q).inv) ≫
      (map_exact T (direct σ)).δ q (q+1) rfl =
    (direct σ).map (lift T q) ≫ Cech.π σ I (q+1) ≫
      (compareHomology (Cech.K σ I) (q+1)).inv := by
  unfold Cech.π compareHomology
  simp only [assoc]
  rw [represent_comp]
  rw [← assoc,← assoc,assoc _ (ShortComplex.homologyπ _),represent,assoc]
  exact snake T σ q

theorem class_map (q : ℕ) :
    Cech.π σ J q ≫ (Cech.iso σ J q).inv ≫ connecting (direct σ) T q =
    (direct σ).map (lift T q) ≫ Cech.π σ I (q+1) ≫ (Cech.iso σ I (q+1)).inv := by
  unfold Cech.iso connecting
  simp only [Iso.trans_inv,assoc,Iso.inv_hom_id_assoc]
  simpa only [assoc] using congrArg (fun v => v ≫ (I.isoRightDerivedObj (direct σ) (q+1)).inv)
    (classes T σ q)

theorem representative (q : ℕ) (x : Sec (syz J q) ⊤) :
    action (connecting (direct σ) T q) ⊤ (Leray.representative σ J q x) =
    Leray.representative σ I (q+1) (action (lift T q) ⊤ x) := by
  let y := (topSec σ _).symm x
  change action _ ⊤ (action (Cech.iso σ J q).inv ⊤ (action (Cech.π σ J q) ⊤ y)) = _
  rw [action_comp,action_comp,class_map,← action_comp,← action_comp]
  rfl
end Oka.Grauert.LerayBoundary
