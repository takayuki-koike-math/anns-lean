module

public import Oka.TraceReductionDelta

/-! The completed connecting morphism is computed at each order by the connecting morphism of the reduced short exact sequence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceReduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily RegularSequence StalkModule StalkRing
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
variable (flat : ∀ x, f x ∈ zeros P → FlatOver u C.X₃ d x)

theorem agrees :
    TraceLong.boundary u q c p d a b h k h₁ h₃ l = boundary u q p d h l flat := by
  apply TraceContinuity.unique u q c p d a b (SupportTrace.last h k) h₃ l l
    (TraceContinuity.of_le p D le_rfl)
  intro x
  rw [TraceLong.boundary_into]
  apply TraceTower.ext u (q+1) p d C.X₁ l
  intro n
  exact (delta_send u q p d h l flat n x).symm

theorem evaluate (n : ℕ) (x : TraceTower.threads u q p d C.X₃ l) :
    TraceTower.ev u (q+1) p d C.X₁ l n
        (TraceLong.boundary u q c p d a b h k h₁ h₃ l x) =
      fibreBoundary f p (powers u d h l flat n) q (TraceTower.ev u q p d C.X₃ l n x) := by
  rw [agrees u q c p d a b h k h₁ h₃ l flat]
  rfl

include k a b c h₁ h₂ h₃ in
theorem long_exact :
    Function.Exact (TraceTower.map u q p d C.f l l le_rfl)
        (TraceTower.map u q p d C.g l l le_rfl) ∧
    Function.Exact (TraceTower.map u q p d C.g l l le_rfl)
        (boundary u q p d h l flat) ∧
    Function.Exact (boundary u q p d h l flat)
        (TraceTower.map u (q+1) p d C.f l l le_rfl) := by
  rw [← agrees u q c p d a b h k h₁ h₃ l flat]
  exact TraceLong.long_exact u q c p d a b h k h₁ h₂ h₃ l
end Oka.Grauert.TraceReduction
