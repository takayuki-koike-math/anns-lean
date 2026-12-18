module

public import Oka.TraceBaseTransition

/-! The first stage is the ordinary quotient. Its comparison intertwines the residue map on the source with the map of inverse-image sheaves. -/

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

def congr (M : SheafOfModules.{0} R) (h : Q = P) :
    ↥(fibre u q c p (TraceIdeal.cut u d Q M)) ≃ₗ[ℂ]
      ↥(fibre u q c p (TraceIdeal.cut u d P M)) :=
  by subst Q; exact LinearEquiv.refl _ _

omit [T2Space X] [T2Space Y] in
theorem congr_out (h : Q = P) (x : target f p M q) :
    congr u q c p d M h (rightMap f p (TraceIdeal.out u d Q M) q x) =
      rightMap f p (TraceIdeal.out u d P M) q x := by
  subst Q
  rfl

def first :
    ↥(cohomology u M q c p W 1) ≃ₗ[ℂ] ↥(fibre u q c p (TraceIdeal.cut u d P M)) :=
  (identify u q c p d a b hf l e W hw k 1).trans
    (congr u q c p d M (TraceStability.power_one P D))

theorem first_change (x : Adic.E u q c p M) :
    first u q c p d a b hf l e W hw k
      (LocalAdic.change u M q c p W a hw 1 (Submodule.Quotient.mk x)) =
      rightMap f p (TraceIdeal.out u d P M) q (SupportTrace.equiv u.σ c p M hf q x) := by
  rw [first,LinearEquiv.trans_apply,identify_change]
  exact congr_out u q c p d (TraceStability.power_one P D) _
end Oka.Grauert.TraceBase
