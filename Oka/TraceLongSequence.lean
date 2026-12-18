module

public import Oka.TraceLongBoundary

/-! All three exactness assertions for the long sequence of inverse limits. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceLong
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable {C C' : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact)
variable (k : ProperSupport f C.X₂) (h₁ : Coherent R C.X₁) (h₂ : Coherent R C.X₂) (h₃ : Coherent R C.X₃)
variable {P Q : Ideals S} (l : Local P)

include a b c h k h₁ h₂ h₃

theorem between :
    Function.Exact (TraceTower.map u q p d C.f l l le_rfl)
      (TraceTower.map u q p d C.g l l le_rfl) := by
  have t := lift_exact u c p d a b (SupportTrace.first h k) h₁ l k h₂ (SupportTrace.last h k) h₃
    (TraceTower.induced u.σ p q C.f) (TraceTower.induced u.σ p q C.g)
    (TraceFamily.exact₂ u.σ p q h)
  rwa [lift_coefficient,lift_coefficient] at t

theorem last :
    Function.Exact (TraceTower.map u q p d C.g l l le_rfl)
      (boundary u q c p d a b h k h₁ h₃ l) := by
  have t := lift_exact u c p d a b k h₂ l (SupportTrace.last h k) h₃ (SupportTrace.first h k) h₁
    (TraceTower.induced u.σ p q C.g) (delta u q p h) (TraceFamily.exact₃ u.σ p q h)
  rw [lift_coefficient] at t
  exact t

theorem first :
    Function.Exact (boundary u q c p d a b h k h₁ h₃ l)
      (TraceTower.map u (q+1) p d C.f l l le_rfl) := by
  have t := lift_exact u c p d a b (SupportTrace.last h k) h₃ l (SupportTrace.first h k) h₁ k h₂
    (delta u q p h) (TraceTower.induced u.σ p (q+1) C.f) (TraceFamily.exact₁ u.σ p q h)
  rw [lift_coefficient] at t
  exact t

theorem long_exact :
    Function.Exact (TraceTower.map u q p d C.f l l le_rfl)
        (TraceTower.map u q p d C.g l l le_rfl) ∧
    Function.Exact (TraceTower.map u q p d C.g l l le_rfl)
        (boundary u q c p d a b h k h₁ h₃ l) ∧
    Function.Exact (boundary u q c p d a b h k h₁ h₃ l)
        (TraceTower.map u (q+1) p d C.f l l le_rfl) :=
  ⟨between u q c p d a b h k h₁ h₂ h₃ l, last u q c p d a b h k h₁ h₂ h₃ l,
    first u q c p d a b h k h₁ h₂ h₃ l⟩
end Oka.Grauert.TraceLong
