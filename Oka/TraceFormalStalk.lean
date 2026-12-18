module

public import Oka.TraceChartRepresentative

/-! Transport the source of formal functions by the intrinsic linear proper base change isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFormal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower LocalAdic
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
variable (l : Local P) {W : Equations S p (P p)} (w : TraceChart.Fits W)
variable [T2Space X] (hf : ProperSupport f M)

def linear :
    let _ := StalkModule.structureAt c (Parameter.image u M q) p
    Adic.E u q c p M ≃ₗ[StalkRing.stalk S p] H u.σ p M q :=
  TraceGerm.linear u.σ c p M hf q

def transport (P : Ideals S) :
    LocalAdic.completion u M q c p (P p) ≃ TraceTower.completion u q p M P :=
  let _ := StalkRing.ring D p
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  (AdicCompletion.congr (P p) (linear u q c p hf)).toEquiv

theorem transport_jet {x : LocalAdic.completion u M q c p (P p)} {v : Adic.E u q c p M}
    (h : FormalComparison.Represents D c p (P p) (Parameter.image u M q) x n v) :
    jet u q p M P n (transport u q c p hf P x) =
      (multiples u q p M P n).mkQ (SupportTrace.equiv u.σ c p M hf q v) := by
  let _ := StalkRing.ring D p
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  exact FormalComparison.reduce_map (P p) (linear u q c p hf).toLinearMap
    (n := n) (x := x) (v := v) h

theorem transport_of (P : Ideals S) (v : Adic.E u q c p M) :
    transport u q c p hf P (LocalAdic.toCompletion u M q c p (P p) v) =
      TraceTower.of u q p M P (SupportTrace.equiv u.σ c p M hf q v) := by
  let _ := StalkRing.ring D p
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  exact AdicCompletion.map_of (P p) (linear u q c p hf).toLinearMap v
end Oka.Grauert.TraceFormal
