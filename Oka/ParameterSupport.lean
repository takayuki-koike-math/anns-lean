module

public import Oka.ParameterComparison
public import Oka.ParameterUnits
public import Oka.FibreSupportClasses

/-! Location of quotient and annihilator sheaves and their higher direct images, including nonreduced fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}


theorem quotient_killed (T : Thickening R A) (M : SheafOfModules.{0} R)
    (s : Coeff R ⊤) : times T (modBy T M s) s = 0 := by
  rw [← cancel_epi (cokernel.π (times T M s)),← natural,cokernel.condition,comp_zero]

theorem ann_killed (T : Thickening R A) (M : SheafOfModules.{0} R)
    (s : Coeff R ⊤) : times T (ann T M s) s = 0 := by
  rw [← cancel_mono (kernel.ι (times T M s)),natural,kernel.condition,zero_comp]

theorem killed_off (a : Atlas A) {s : Coeff R ⊤} (e : times T M s = 0)
    (x : X) (h : x ∈ moduleSupport M) : value T s x = 0 := by
  by_contra hn
  obtain ⟨V,hv,d,hd⟩ := inverse a T x s hn
  apply h
  refine ⟨V,hv,?_⟩
  intro W i t
  have he : ρ R (le_top (a := W)) s • t = 0 :=
    (congrArg (fun v : M ⟶ M => action v W t) e).trans rfl
  have hd' : ρ R i d * ρ R le_top s = 1 := by
    rw [← Transfer.rr i (le_top (a := V)) s,← map_mul,hd,map_one]
  exact (one_smul (Coeff R W) t).symm.trans (by rw [← hd',mul_smul,he,smul_zero])

def ZeroOnlyAt (D : Thickening S B) (z : Coeff S ⊤) (p : Y) : Prop :=
  ∀ y, value D z y = 0 → y = p

variable (z : Coeff S ⊤)

theorem at_mod (b : Atlas B) (hp : ZeroOnlyAt D z p) (L : SheafOfModules.{0} S) :
    PointSupported p (modBy D L z) :=
  fun y hy => hp y (killed_off b (quotient_killed D L z) y hy)

theorem at_ann (b : Atlas B) (hp : ZeroOnlyAt D z p) (L : SheafOfModules.{0} S) :
    PointSupported p (ann D L z) :=
  fun y hy => hp y (killed_off b (ann_killed D L z) y hy)

theorem over (u : Layers.Lift T D g) (a : Atlas A) (hp : ZeroOnlyAt D z p)
    (M : SheafOfModules.{0} R) : Serre.OverPoint f p (fibre u M z) := by
  intro x hx
  apply hp
  rw [← value_pull u]
  exact killed_off a (quotient_killed _ _ _) x hx

end Oka.Grauert.Parameter
