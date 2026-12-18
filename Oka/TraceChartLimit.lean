module

public import Oka.TraceChartTrace

/-! Identifying the local system of derived-image stalks with compatible classes on the actual fibre. -/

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

theorem commutes (e : n ≤ m) (x : directSystem u M q c p W) :
    TraceTower.down u q p d M l e (atLevel u q c p d l w hf m (x.val m)) =
      atLevel u q c p d l w hf n (x.val n) :=
  (atLevel_down u q c p d l w hf e (x.val m)).symm.trans
    (congrArg (atLevel u q c p d l w hf n)
      ((images (openLift u W.U) (localSource (f := f) M W.U) q (subScalars W.U c)
        W.x W.list).compatible x e))

def system : directSystem u M q c p W ≃+ TraceTower.threads u q p d M l where
  toFun x := ⟨fun n => atLevel u q c p d l w hf n (x.val n),
    fun {_ _} e => commutes u q c p d l w hf e x⟩
  invFun y := ⟨fun n => (atLevel u q c p d l w hf n).symm (y.val n), by
    intro k n
    apply (atLevel u q c p d l w hf n).injective
    have r := Nat.le_add_left n k
    refine (atLevel_down u q c p d l w hf r
      ((atLevel u q c p d l w hf (k+n)).symm (y.val (k+n)))).trans ?_
    rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
    exact y.property r⟩
  left_inv x := Subtype.ext (funext fun n => (atLevel u q c p d l w hf n).symm_apply_apply _)
  right_inv y := Subtype.ext (funext fun n => (atLevel u q c p d l w hf n).apply_symm_apply _)
  map_add' x y := Subtype.ext (funext fun n => map_add (atLevel u q c p d l w hf n) _ _)

theorem system_apply (x : directSystem u M q c p W) (n : ℕ) :
    TraceTower.ev u q p d M l n (system u q c p d l w hf x) =
      atLevel u q c p d l w hf n (x.val n) := rfl
end Oka.Grauert.TraceChart
