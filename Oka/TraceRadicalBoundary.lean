module

public import Oka.TraceRadicalLift

/-! The restriction in the zero set is a morphism of long exact sequences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceRadical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceContinuity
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

variable (t : Local Q) (j : Refines D p P Q)

theorem boundary (x : threads u q p d C.X₃ l) :
    restrict u (q+1) c p d a b (SupportTrace.first h k) h₁ l t j
        (TraceLong.boundary u q c p d a b h k h₁ h₃ l x) =
      TraceLong.boundary u q c p d a b h k h₁ h₃ t
        (restrict u q c p d a b (SupportTrace.last h k) h₃ l t j x) :=
  DFunLike.congr_fun (lift u q c p d a b (SupportTrace.last h k) h₃ l (SupportTrace.first h k) h₁
    t j (TraceLong.delta u q p h)) x

theorem boundary_le (e : P ≤ Q) (x : threads u q p d C.X₃ l) :
    TraceTower.map u (q+1) p d (𝟙 C.X₁) l t e
        (TraceLong.boundary u q c p d a b h k h₁ h₃ l x) =
      TraceLong.boundary u q c p d a b h k h₁ h₃ t
        (TraceTower.map u q p d (𝟙 C.X₃) l t e x) := by
  have j := of_le p D (e p)
  have r := boundary u q c p d a b h k h₁ h₃ l t j x
  rwa [agrees u (q+1) c p d a b (SupportTrace.first h k) h₁ l t j e,
    agrees u q c p d a b (SupportTrace.last h k) h₃ l t j e] at r
end Oka.Grauert.TraceRadical
