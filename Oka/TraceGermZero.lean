module

public import Oka.TraceGermBoundary
public import Oka.SupportBoundaryNatural
public import Oka.SupportBoundarySupport
public import Oka.SectionCalculus

/-! The germ formula identifies the action at degree zero, calculated on a common representative. -/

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

theorem restrict_smul (hu : p ∈ U) (a : Coeff S U) (s : Sec (push σ M) U) :
    aa (scalar σ p M (StalkRing.germ S hu a)) ⊤ (ProperBase.restrict σ p M hu s) =
      ProperBase.restrict σ p M hu (a • s) := by
  rw [scalar_germ]
  have r := TraceScalar.apply_top M (contained p f hu) (pull σ U a)
    le_rfl (contained p f hu) (upstairs σ M U s)
  rw [ρ_id] at r
  exact r

theorem zero_class (hu : p ∈ U) (a : Coeff S U) (s : Sec (push σ M) U) :
    let _ := moduleAt σ p M 0
    let e := (Sheaf.H.equiv₀ (trace f p M) (isTerminalTop (α := Opens (Fiber f p)))).symm
    StalkRing.germ S hu a • e (ProperBase.restrict σ p M hu s) =
      e (ProperBase.restrict σ p M hu (a • s)) := by
  let e := (Sheaf.H.equiv₀ (trace f p M) (isTerminalTop (α := Opens (Fiber f p)))).symm
  exact (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens (Fiber f p)))
    (scalar σ p M (StalkRing.germ S hu a)) (ProperBase.restrict σ p M hu s)).trans
      (congrArg e (restrict_smul σ p M hu a s))

variable [T2Space X] (h : ProperSupport f M)

theorem degree_zero (z : StalkRing.stalk S p) (x : source σ c p M 0) :
    let _ := moduleAt σ p M 0
    SupportTrace.equiv σ c p M h 0 (StalkModule.act z x) =
      z • SupportTrace.equiv σ c p M h 0 x := by
  let _ := moduleAt σ p M 0
  obtain ⟨y,rfl⟩ := (StalkModule.ofIso c p (Grauert.zeroth σ M)).symm.surjective x
  obtain ⟨U,hu,a,s,rfl,rfl⟩ := StalkModule.representatives z y
  let t := (Grauert.zeroth σ M).inv
  change SupportTrace.equiv σ c p M h 0
    (StalkModule.act (StalkRing.germ S hu a) (morph c p t (germ c _ hu s))) =
    StalkRing.germ S hu a • SupportTrace.equiv σ c p M h 0 (morph c p t (germ c _ hu s))
  rw [← StalkModule.act_natural c p t,StalkModule.act_germ]
  unfold t
  rw [SupportTrace.germ_formula,SupportTrace.germ_formula]
  exact (zero_class σ p M hu a s).symm
end Oka.Grauert.TraceGerm
