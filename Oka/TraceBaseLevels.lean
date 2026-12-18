module

public import Oka.TraceBaseIsolated

/-! Complex-linear excision on the original fibre, for every power of an ideal supported at one point. -/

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
variable {J : Ideal (stalk S p)} (e : P p = J) (W : Equations S p J)
variable (hw : W.closedAt D) (k : zeros P ⊆ {p})

def fibre (M : SheafOfModules.{0} R) : ModuleCat ℂ :=
  let _ := TraceGerm.complex u.σ c p M q
  ModuleCat.of ℂ (target f p M q)

def identify (n : ℕ) :
    ↥(cohomology u M q c p W n) ≃ₗ[ℂ] ↥(fibre u q c p (TraceTower.piece u d P M n)) := by
  subst J
  let _ := TraceGerm.complex u.σ c p (TraceTower.piece u d P M n) q
  exact (excision u M q c p W a hw n).symm.trans
    ((TraceChart.image u q c p d l (fits b W hw k) M n).trans
      (TraceGerm.complexLinear u.σ c p _ q (TraceChart.proper u d hf P n)))


theorem identify_specialize (n : ℕ) (x : Adic.E u q c p M) :
    identify u q c p d a b hf l e W hw k n (specialize u M q c p W a hw n x) =
      rightMap f p (TraceTower.π u d P M n) q (SupportTrace.equiv u.σ c p M hf q x) := by
  subst J
  unfold identify specialize
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  exact TraceChart.atLevel_send u q c p d l (fits b W hw k) hf n x
end Oka.Grauert.TraceBase
