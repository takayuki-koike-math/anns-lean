module

public import Oka.LerayAcyclic

/-! Exactness on global sections. The edge homomorphism detects exactly global boundaries when the direct images are acyclic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R} (J : InjectiveResolution M) (q : ℕ)

theorem zero_iso : IsIso (Cech.π σ J 0) := by
  have := epi_class σ J 0
  have : Mono (Cech.π σ J 0) := by
    constructor
    intro L u v e
    ext U t
    apply π_injective σ J (U := U.unop)
    exact (congrArg (fun w : L ⟶ Cech.H σ J 0 => action w U.unop t) e)
  exact isIso_of_mono_of_epi _

theorem onto (h : Good σ J) : Function.Surjective (pointClass σ J q) := by
  refine Function.Surjective.comp (g := action (Cech.π σ J q) ⊤) ?_
    (topSec σ _).symm.surjective
  cases q with
  | zero =>
    have := zero_iso σ J
    intro x
    refine ⟨action (inv (Cech.π σ J 0)) ⊤ x,?_⟩
    rw [action_comp,IsIso.inv_hom_id]
    rfl
  | succ n => exact lift_class σ J n h

theorem vanishes (h : Good σ J) (x : Sec (syz J q) ⊤) :
    pointClass σ J q x = 0 ↔ Cech.Boundary J q x := by
  let y := (topSec σ (syz J q)).symm x
  refine ⟨?_,fun e => Cech.global_boundary σ y e⟩
  intro e
  change action (Cech.π σ J q) ⊤ y = 0 at e
  cases q with
  | zero =>
    have := zero_iso σ J
    exact Cech.inj (inferInstance : Mono (Cech.π σ J 0)) ⊤
      (e.trans (map_zero _).symm)
  | succ n =>
    obtain ⟨b,hb⟩ := SiteSections.exists_kernelSection (Cech.π σ J (n+1)) ⊤ y e
    obtain ⟨z,hz⟩ := lift_boundary σ J n h b
    refine ⟨topSec σ _ z,?_⟩
    change action (fromTerm σ J n) ⊤ z = y
    rw [← factor,← action_comp,hz]
    exact hb
end Oka.Grauert.Leray
