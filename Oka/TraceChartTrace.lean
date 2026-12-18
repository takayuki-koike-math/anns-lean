module

public import Oka.TraceChartImage

/-! Comparison with intrinsic fibre cohomology at each level, using only properness on the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChart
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
variable {V : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable {Z : Ideals S} {F : SheafOfModules.{0} R} {i j n m : ℕ}
variable (l : Local P) {W : Equations S p (P p)} (w : Fits W)
variable [T2Space X] (hf : ProperSupport f M)

omit [T2Space X] in
include hf in
theorem proper (P : Ideals S) (n : ℕ) : ProperSupport f (TraceTower.piece u d P M n) :=
  Godement.proper_subset hf (Parameter.epi_support M (TraceTower.π u d P M n))

def atLevel (n : ℕ) :
    stalkPiece u M q c p W n ≃+ TraceTower.level u q p d P M n :=
  (image u q c p d l w M n).toAddEquiv.trans
    (SupportTrace.equiv u.σ c p _ (proper u d hf P n) q)

theorem atLevel_apply (n : ℕ) (x : stalkPiece u M q c p W n) :
    atLevel u q c p d l w hf n x =
      SupportTrace.equiv u.σ c p _ (proper u d hf P n) q (image u q c p d l w M n x) := rfl

theorem atLevel_send (n : ℕ) (x : Adic.E u q c p M) :
    atLevel u q c p d l w hf n
      (pushMap (openLift u W.U) q (subScalars W.U c) W.x (projection u p M W n)
        (germOpen u M q c p W x)) =
      TraceTower.send u q p d P M n (SupportTrace.equiv u.σ c p M hf q x) := by
  rw [atLevel_apply,image_projection]
  exact SupportTrace.natural u.σ c p hf (proper u d hf P n) (TraceTower.π u d P M n) q x

theorem atLevel_down (e : n ≤ m) (x : stalkPiece u M q c p W m) :
    atLevel u q c p d l w hf n
      (pushMap (openLift u W.U) q (subScalars W.U c) W.x (shrink u p M W e) x) =
      TraceTower.down u q p d M l e (atLevel u q c p d l w hf m x) := by
  rw [atLevel_apply,image_down]
  exact SupportTrace.natural u.σ c p (proper u d hf P m) (proper u d hf P n)
    (TraceTower.transition u d M l e) q (image u q c p d l w M m x)
end Oka.Grauert.TraceChart
