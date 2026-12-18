module

public import Oka.TraceChartLimit

/-! A representative at a fixed order computes that coordinate of the local formal comparison in the intrinsic system. -/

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

theorem on_rep {x : LocalAdic.completion u M q c p (P p)} {v : Adic.E u q c p M}
    (h : FormalComparison.Represents D c p (P p) (Parameter.image u M q) x n v) :
    TraceTower.ev u q p d M l n
        (system u q c p d l w hf (LocalAdic.compare u M q c p W x)) =
      TraceTower.send u q p d P M n (SupportTrace.equiv u.σ c p M hf q v) := by
  rw [system_apply]
  change atLevel u q c p d l w hf n (Adic.compare (openLift u W.U)
    (localSource (f := f) M W.U) q (subScalars W.U c) W.x (mixed W.list n)
    ((LocalAdic.model u M q c p W x).val n)) = _
  rw [FormalComparison.local_rep u M q c p W h,Adic.compare_mk]
  exact atLevel_send u q c p d l w hf n v

theorem on_germ (v : Adic.E u q c p M) :
    system u q c p d l w hf
        (LocalAdic.compare u M q c p W (toCompletion u M q c p (P p) v)) =
      TraceTower.into u q p d M l (SupportTrace.equiv u.σ c p M hf q v) :=
  TraceTower.ext u q p d M l (fun n => on_rep u q c p d l w hf
    (FormalComparison.into_rep D c p (P p) v n))
end Oka.Grauert.TraceChart
