module

public import Oka.ProperSupportLift
public import Oka.FiniteFibreVanishing

/-! Vanishing at a finite fibre on the support using disjoint lifts and support excision, without scalar or analytic hypotheses. -/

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


theorem supported_germs [T2Space X] (h : ProperSupport f M)
    (hf : (moduleSupport M ∩ Fiber f p).Finite) (q : ℕ)
    (D : Opens Y) (hp : p ∈ D) (s : Sec (derived σ M (q+1)) D) :
    ∃ (V : Opens Y), p ∈ V ∧ ∃ i : V ≤ D, rst _ i s = 0 := by
  let J := injectiveResolution M
  let e := Cech.iso σ J (q+1)
  obtain ⟨V,i,hv,z,hz⟩ := Cech.lift_class σ J (q+1) (action e.hom D s) p hp
  obtain ⟨W,j,hw,K,k,hK,v,hb⟩ :=
    supported_lift h hv hf (proj J q) (row_exact J q).epi_g (upstairs σ _ V z)
  refine ⟨W,hw,j.trans i,Cech.inj (b := e.hom) inferInstance W ?_⟩
  rw [map_zero,action_res,← rst_rst _ j i,← hz,← action_res]
  apply Cech.global_boundary
  exact hK.boundary J k ⟨v,hb⟩

theorem supported_vanishes [T2Space X] (h : ProperSupport f M)
    (hf : (moduleSupport M ∩ Fiber f p).Finite) (q : ℕ)
    (ht : (derived σ M (q+1)).IsFiniteType) : p ∉ moduleSupport (derived σ M (q+1)) :=
  off_of_germs ht (supported_germs σ h hf q)

end Oka.Grauert.Relative
