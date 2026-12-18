module

public import Oka.TraceLongExact

/-! The boundary on compatible classes over an arbitrary ideal. Exactness of the coefficient sequence at every quotient level is not required. -/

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

abbrev delta : H u.σ p C.X₃ q →ₗ[StalkRing.stalk S p] H u.σ p C.X₁ (q+1) :=
  TraceGerm.delta u.σ p q h

def boundary : threads u q p d C.X₃ l →ₗ[StalkRing.stalk S p] threads u (q+1) p d C.X₁ l :=
  lift u c p d a b (SupportTrace.last h k) h₃ l (SupportTrace.first h k) h₁ (delta u q p h)

theorem boundary_into (x : H u.σ p C.X₃ q) :
    boundary u q c p d a b h k h₁ h₃ l (into u q p d C.X₃ l x) =
      into u (q+1) p d C.X₁ l (fibreBoundary f p h q x) :=
  lift_into u c p d a b (SupportTrace.last h k) h₃ l (SupportTrace.first h k) h₁
    (delta u q p h) x

theorem boundary_equiv (x : completion u q p C.X₃ P) :
    boundary u q c p d a b h k h₁ h₃ l
        (TraceFormal.equiv u q c p d a b (SupportTrace.last h k) h₃ l x) =
      TraceFormal.equiv u (q+1) c p d a b (SupportTrace.first h k) h₁ l
        (complete u p P (delta u q p h) x) :=
  lift_equiv u c p d a b (SupportTrace.last h k) h₃ l (SupportTrace.first h k) h₁
    (delta u q p h) x
end Oka.Grauert.TraceLong
