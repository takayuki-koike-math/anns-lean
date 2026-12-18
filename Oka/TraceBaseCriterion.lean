module

public import Oka.TraceBaseCompare

/-! Intrinsic tests for the classical base change map, valid already for a sheaf with proper support. -/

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

abbrev beta (M : SheafOfModules.{0} R) :=
  TraceIdeal.reduce u q p d M (TraceFormal.point_local D b p)

include hf
theorem criterion :
    (Function.Injective (FlatFamily.beta u M c a b q p) ↔ Function.Injective (beta u q p d b M)) ∧
    (Function.Surjective (FlatFamily.beta u M c a b q p) ↔ Function.Surjective (beta u q p d b M)) :=
  compare_first u q c p d a b hf (TraceFormal.point_local D b p) (along_point p D)
    (coordinates D b p) (coordinates_closed D b p) (zeros_along D isClosed_singleton).le

theorem bijective :
    Function.Bijective (FlatFamily.beta u M c a b q p) ↔ Function.Bijective (beta u q p d b M) :=
  and_congr (criterion u q c p d a b hf).1 (criterion u q c p d a b hf).2

theorem good :
    Function.Surjective (FlatFamily.beta u M c a b q p) ↔ TraceChange.Good u q p d M :=
  (criterion u q c p d a b hf).2.trans
    (TraceIdeal.onto u q p d (TraceIdeal.kills u p d M (TraceFormal.point_local D b p)))

theorem reduction :
    Function.Bijective (FlatFamily.beta u M c a b q p) ↔
      TraceChange.Reduces u.σ p q (maximal D p) (toClosed u d {p} M) := by
  have t := (bijective u q c p d a b hf).trans
    (TraceIdeal.bijective u q p d (TraceIdeal.kills u p d M (TraceFormal.point_local D b p)))
  rw [TraceFormal.pointIdeal,along_point] at t
  exact t
end Oka.Grauert.TraceBase
