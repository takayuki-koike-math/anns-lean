module

public import Oka.TraceFamilyBound

/-! Under properness at a point the transported action coincides with the germ action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable [T2Space X] (h : ProperAt f p)

theorem degree_zero (z : StalkRing.stalk S p) (x : source σ c p M 0) :
    let _ := TraceGerm.moduleAt σ p M 0
    ProperBase.equiv σ c p M h 0 (StalkModule.act z x) =
      z • ProperBase.equiv σ c p M h 0 x := by
  let _ := TraceGerm.moduleAt σ p M 0
  obtain ⟨y,rfl⟩ := (StalkModule.ofIso c p (Grauert.zeroth σ M)).symm.surjective x
  obtain ⟨U,hu,a,s,rfl,rfl⟩ := StalkModule.representatives z y
  let t := (Grauert.zeroth σ M).inv
  change ProperBase.equiv σ c p M h 0
    (StalkModule.act (StalkRing.germ S hu a) (morph c p t (germ c _ hu s))) =
    StalkRing.germ S hu a • ProperBase.equiv σ c p M h 0 (morph c p t (germ c _ hu s))
  rw [← StalkModule.act_natural c p t,StalkModule.act_germ]
  unfold t
  rw [ProperBase.germ_formula,ProperBase.germ_formula]
  exact (TraceGerm.zero_class σ p M hu a s).symm

theorem at_smul (q : ℕ) (z : StalkRing.stalk S p) (x : source σ c p M q) :
    let _ := TraceGerm.moduleAt σ p M q
    ProperBase.equiv σ c p M h q (StalkModule.act z x) =
      z • ProperBase.equiv σ c p M h q x := by
  induction q generalizing M with
  | zero => exact degree_zero σ c p M h z x
  | succ n ih =>
    let C := resolution M
    have t := resolution_exact M
    let _ := TraceGerm.moduleAt σ p C.X₃ n
    let _ := TraceGerm.moduleAt σ p M (n+1)
    obtain ⟨y,rfl⟩ := left_onto σ c p M n x
    have a : boundary σ c p t n (StalkModule.act z y) =
        StalkModule.act z (boundary σ c p t n y) :=
      StalkModule.act_natural c p ((Horseshoe.longExact (direct σ) t).connecting n) z y
    rw [← a,resolution_formula,resolution_formula]
    exact (congrArg (fibreBoundary f p t n) (ih C.X₃ y)).trans
      (TraceGerm.delta_smul σ p n t z (ProperBase.equiv σ c p C.X₃ h n y))

theorem at_agrees (q : ℕ) (z : StalkRing.stalk S p) (x : target f p M q) :
    (let _ := ProperBase.atModule σ c p M h q; z • x) =
    (let _ := TraceGerm.moduleAt σ p M q; z • x) := by
  obtain ⟨y,rfl⟩ := (ProperBase.equiv σ c p M h q).surjective x
  exact (ProperBase.at_eq σ c p M h q z y).symm.trans (at_smul σ c p M h q z y)
end Oka.Grauert.TraceFamily
