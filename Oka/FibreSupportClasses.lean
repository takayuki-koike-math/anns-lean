module

public import Oka.PointSupportSections
public import Oka.PointCohomology

/-! A sheaf supported on a fibre yields the same global quotient of cycles as its cohomology sheaf on the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {p : Y} {V : Opens Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
open Resolution


def OverPoint (f : TopCat.of X ⟶ TopCat.of Y) (p : Y)
    (M : SheafOfModules.{0} R) : Prop := ∀ x ∈ moduleSupport M, f x = p

variable (h : OverPoint f p M) (J : InjectiveResolution M) (q : ℕ)

include h

theorem over_carries (hp : p ∈ V) : Carries M ⊤ (pre f V) :=
  fun x _ hx => show f x ∈ V by rw [h x hx]; exact hp

theorem over_zero (x : Sec (syz J q) ⊤) :
    pointClass σ J q x = 0 ↔ Cech.Boundary J q x := by
  let y := (topSec σ (syz J q)).symm x
  change action (Cech.π σ J q) ⊤ y = 0 ↔ _
  constructor
  · intro he
    obtain ⟨V,i,hv,hb⟩ := (Cech.quotient_zero σ y).mp he p trivial
    exact (over_carries h hv).boundary J le_top hb
  · exact fun he => Cech.global_boundary σ y he

variable [T1Space Y]

theorem over_direct :
    PointSupported p (((direct σ).rightDerived q).obj M) := by
  apply support_direct_le σ M q isClosed_singleton
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem over_onto : Function.Surjective (pointClass σ J q) := by
  intro s
  obtain ⟨V,i,hv,t,ht⟩ := Cech.lift_class σ J q s p trivial
  obtain ⟨x,hx⟩ := (over_carries h hv).extend J le_top (upstairs σ _ V t)
  have ha := (over_direct σ h q).iso (Cech.iso σ J q).symm
  refine ⟨x,(ha.carries hv).sec_injective i ?_⟩
  change rst _ i (action (Cech.π σ J q) ⊤ ((topSec σ _).symm x)) = _
  rw [← action_res,← ht]
  exact congrArg _ ((upstairs σ _ V).injective hx)

end Oka.Grauert.Serre
