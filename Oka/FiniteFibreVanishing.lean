module

public import Oka.FiniteFibreShrink
public import Oka.StalkVanish
public import Oka.RelativeBoundary

/-! Vanishing near any single finite fibre of a proper map for all positive degrees whose higher image is of finite type. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Relative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening Transfer AnalyticSheaf Cartan Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X}
variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D P : Opens Y} {p : Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R}


theorem vanishes_near_finite [T2Space X] (h : IsProperMap f) (hf : (Fiber f p).Finite)
    (M : SheafOfModules.{0} R) (q : ℕ) (ht : (derived σ M (q+1)).IsFiniteType) :
    p ∉ moduleSupport (derived σ M (q+1)) := by
  let J := injectiveResolution M
  let e := Cech.iso σ J (q+1)
  apply off_of_germs ht
  intro D hp s
  obtain ⟨V,i,hv,z,hz⟩ := Cech.lift_class σ J (q+1) (action e.hom D s) p hp
  have he : Epi (proj J q) := (row_exact J q).epi_g
  obtain ⟨W,j,hw,v,hb⟩ := push_lift_at h hv hf (proj J q) he (upstairs σ _ V z)
  refine ⟨W,hw,j.trans i,Cech.inj (b := e.hom) inferInstance W ?_⟩
  rw [map_zero,action_res,← rst_rst _ j i,← hz,← action_res]
  exact Cech.global_boundary σ _ ⟨v,hb⟩

end Oka.Grauert.Relative
