module

public import Oka.TraceBaseJets

/-! Coordinates on the source of the base change square, allowing an independently specified ideal of the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W' : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X]
variable [T2Space Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable {J : Ideal (stalk S p)} (e : P p = J)

def sourceEquiv {J' : Ideal (stalk S p)} (n : ℕ) (r : J' = power D P n p) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.complex u.σ c p M q
    let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
    let _ := TraceGerm.tower u.σ c p M q
    jet u M q c p J n ≃ₗ[ℂ] (target f p M q ⧸ TraceChange.multiples u.σ p q J' M) := by
  subst J J'
  exact jets u q c p hf P n

omit [T2Space Y] in
theorem sourceEquiv_mk {J' : Ideal (stalk S p)} (n : ℕ)
    (r : J' = power D P n p) (x : Adic.E u q c p M) :
    let _ := TraceGerm.moduleAt u.σ p M q
    sourceEquiv u q c p hf e n r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (SupportTrace.equiv u.σ c p M hf q x) := by
  subst J J'
  exact jets_mk u q c p hf P n x
end Oka.Grauert.TraceBase
