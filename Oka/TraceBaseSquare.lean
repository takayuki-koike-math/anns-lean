module

public import Oka.TraceBaseSource

/-! The base change square commutes on all classes, including when the comparison maps fail to be onto. -/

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

theorem square (n : ℕ) (x : jet u M q c p J n) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p (TraceTower.piece u d P M n) q
    identify u q c p d a b hf l e W hw k n (LocalAdic.change u M q c p W a hw n x) =
      TraceIdeal.reduce u q p d M (l.pow D n) (sourceEquiv u q c p hf e n rfl x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  intro _ _
  rw [sourceEquiv_mk,TraceIdeal.reduce_mk]
  exact identify_change u q c p d a b hf l e W hw k n x

theorem first_square (x : jet u M q c p J 1) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p (TraceIdeal.cut u d P M) q
    first u q c p d a b hf l e W hw k (LocalAdic.change u M q c p W a hw 1 x) =
      TraceIdeal.reduce u q p d M l
        (sourceEquiv u q c p hf e 1 (congrFun (TraceStability.power_one P D).symm p) x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  intro _ _
  rw [sourceEquiv_mk,TraceIdeal.reduce_mk]
  exact first_change u q c p d a b hf l e W hw k x
end Oka.Grauert.TraceBase
