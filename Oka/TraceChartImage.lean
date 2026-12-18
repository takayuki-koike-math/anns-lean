module

public import Oka.TraceChartTransition

/-! A levelwise equivalence on derived-image stalks, with its formula on classes from the uncut module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable {Z : Ideals S} {F : SheafOfModules.{0} R} {i j n m : ℕ}
variable (l : Local P) {W : Equations S p (P p)} (w : Fits W)

variable (M : SheafOfModules.{0} R)

def image (n : ℕ) :
    stalkPiece u M q c p W n ≃ₗ[ℂ] Adic.E u q c p (TraceTower.piece u d P M n) :=
  (StalkModule.ofIso (subScalars W.U c) W.x
    (((direct (openLift u W.U).σ).rightDerived q).mapIso (coeff u p d l w M n))).trans
    (imageOpen u (TraceTower.piece u d P M n) q c W.U W.x)

theorem image_apply (n : ℕ) (x : stalkPiece u M q c p W n) :
    image u q c p d l w M n x =
      imageOpen u (TraceTower.piece u d P M n) q c W.U W.x
        (pushMap (openLift u W.U) q (subScalars W.U c) W.x (coeff u p d l w M n).hom x) :=
  rfl

theorem image_commute (v : M ⟶ N) (x : localE u M q c W.U W.x) :
    imageOpen u N q c W.U W.x
      (pushMap (openLift u W.U) q (subScalars W.U c) W.x (restricted (f := f) W.U v) x) =
    pushMap u q c p v (imageOpen u M q c W.U W.x x) :=
  IdealFamily.image_comm u q c W.U W.x v x

theorem image_projection (n : ℕ) (x : Adic.E u q c p M) :
    image u q c p d l w M n
      (pushMap (openLift u W.U) q (subScalars W.U c) W.x (projection u p M W n)
        (germOpen u M q c p W x)) =
    pushMap u q c p (TraceTower.π u d P M n) x := by
  rw [image_apply,← push_comp,coeff_comm,image_commute (W := W),germOpen,
    LinearEquiv.apply_symm_apply]

theorem image_down (e : n ≤ m) (x : stalkPiece u M q c p W m) :
    image u q c p d l w M n
      (pushMap (openLift u W.U) q (subScalars W.U c) W.x (shrink u p M W e) x) =
    pushMap u q c p (TraceTower.transition u d M l e) (image u q c p d l w M m x) := by
  rw [image_apply,← push_comp,coeff_down,push_comp,image_commute (W := W),image_apply]
end Oka.Grauert.TraceChart
