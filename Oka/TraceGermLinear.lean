module

public import Oka.TraceGermZero

/-! The proper-support comparison is linear for the intrinsic stalk action, not relying on transport of scalars. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceGerm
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
variable [T2Space X] (h : ProperSupport f M)
variable (q : ℕ)

theorem equiv_smul (z : StalkRing.stalk S p) (x : source σ c p M q) :
    let _ := moduleAt σ p M q
    SupportTrace.equiv σ c p M h q (StalkModule.act z x) =
      z • SupportTrace.equiv σ c p M h q x := by
  induction q generalizing M with
  | zero => exact degree_zero σ c p M h z x
  | succ n ih =>
    let C := SupportTrace.row σ c M
    have t := SupportTrace.row_exact σ c M
    have k := SupportTrace.proper_right σ c M h
    let _ := moduleAt σ p C.X₃ n
    let _ := moduleAt σ p M (n+1)
    obtain ⟨y,rfl⟩ := SupportTrace.row_onto σ c p M n x
    have a : boundary σ c p t n (StalkModule.act z y) =
        StalkModule.act z (boundary σ c p t n y) :=
      StalkModule.act_natural c p ((Horseshoe.longExact (direct σ) t).connecting n) z y
    rw [← a,SupportTrace.row_formula,SupportTrace.row_formula]
    exact (congrArg (fibreBoundary f p t n) (ih C.X₃ k y)).trans
      (delta_smul σ p n t z (SupportTrace.equiv σ c p C.X₃ k n y))

def linear :
    let _ := StalkModule.structureAt c (im σ M q) p
    let _ := moduleAt σ p M q
    source σ c p M q ≃ₗ[StalkRing.stalk S p] target f p M q := by
  let _ := StalkModule.structureAt c (im σ M q) p
  let _ := moduleAt σ p M q
  exact (SupportTrace.equiv σ c p M h q).toLinearEquiv (equiv_smul σ c p M h q)

theorem linear_apply (x : source σ c p M q) :
    let _ := StalkModule.structureAt c (im σ M q) p
    let _ := moduleAt σ p M q
    linear σ c p M h q x = SupportTrace.equiv σ c p M h q x := rfl

include c h in
theorem finite (t : (im σ M q).IsFiniteType) :
    let _ := moduleAt σ p M q
    Module.Finite (StalkRing.stalk S p) (target f p M q) := by
  let _ := StalkModule.structureAt c (im σ M q) p
  let _ := moduleAt σ p M q
  let _ := StalkModule.finite c (im σ M q) p t
  exact Module.Finite.equiv (linear σ c p M h q)
end Oka.Grauert.TraceGerm
