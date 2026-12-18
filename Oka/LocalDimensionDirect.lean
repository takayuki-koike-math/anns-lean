module

public import Oka.LocalDimensionEstimate
public import Oka.FibreDimensionDirect

/-! The sharp geometric estimate and support bound for thickenings, with no chosen complex scalar map on the thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {T : Thickening R A} {H : Thickening S B} {g : Map A B f}

variable (u : Layers.Lift T H g)

def Control (M : SheafOfModules.{0} R) (q : ℕ) (y : Y) : Prop :=
  Estimate A B f (moduleSupport M) q y ∧
    (y ∈ moduleSupport (((direct u.σ).rightDerived q).obj M) →
      y ∈ jump A f (moduleSupport M) q)

theorem control_small [T2Space X] [SecondCountableTopology X]
    [T2Space Y] [SecondCountableTopology Y] (a : Atlas A) (b : Atlas B)
    (h : ProperSupport f M) (m : Coherent R M) (q : ℕ) (y : Y) :
    Control u M q y := by
  let _ := a.locallyCompact
  let _ := b.locallyCompact
  refine ⟨estimate_small a b g (support_analytic_thickening T a m) h q y,?_⟩
  cases q with
  | zero =>
    rw [jump_zero a]
    exact fun hy => support_direct u.σ h 0 hy
  | succ q =>
    intro hy
    by_contra e
    have r := (not_jump a f _ y q).mp e
    have c := DimensionVanishing.cd_le a (analytic_fibre_support g T a b m y)
      (h.compact isCompact_singleton) r
    exact CohomologicalDimension.vanishes u M _ y a b h
      (c.trans_lt (Nat.lt_succ_self q)) Subset.rfl m hy

theorem control_source (i : moduleSupport M ⊆ U)
    (l : Control (OpenExcision.source u U) (Open.restrict U M) q y) :
    Control u M q y := by
  obtain ⟨c,k⟩ := l
  rw [support_eq] at c
  rw [support_eq,jump_source A f i] at k
  refine ⟨estimate_source i c,fun hy => k ?_⟩
  rwa [← support_iso (OpenExcision.sourceIso u U i q)]

theorem control_target {z : V}
    (l : Control (openLift u V) (Open.restrict (pre f V) M) q z) :
    Control u M q z.val := by
  obtain ⟨c,k⟩ := l
  rw [support_eq] at c
  rw [support_eq,jump_target] at k
  exact ⟨estimate_target c,fun hy => k ((image_support u V z M q).mpr hy)⟩
end Oka.Grauert.LocalDimension
