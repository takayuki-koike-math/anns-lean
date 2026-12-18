module

public import Oka.TraceStabilityError

/-! A finite infinitesimal test for surjectivity of actual specialization, uniform in all cohomological degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceStability
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower Stein.Open Locality
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem power_one (P : Ideals S) (D : Thickening S B) : power D P 1 = P := by
  funext y
  let _ := StalkRing.ring D y
  exact pow_one (P y)

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem first (M : SheafOfModules.{0} R) :
    Function.Surjective (send u q p d (TraceFormal.pointIdeal D p) M 1) ↔
      TraceChange.Good u q p d M := by
  exact Iff.of_eq (congrArg (fun J : Ideals S =>
    Function.Surjective (rightMap f p (TraceIdeal.out u d J M) q))
    (power_one (TraceFormal.pointIdeal D p) D))

include c a b hf hM
theorem point_test :
    ∃ j : ℕ, ∃ h : 1 ≤ j, ∀ m, ∀ r : j ≤ m, ∀ q : ℕ,
      Function.Surjective (down u q p d M (TraceFormal.point_local D b p) (h.trans r)) ↔
        TraceChange.Good u q p d M := by
  obtain ⟨j,h,t⟩ := estimates u c p d a b hf hM (TraceFormal.point_local D b p) 1
  refine ⟨j,h,fun m r q => ?_⟩
  rw [← first u q p d M,← LinearMap.range_eq_top,← LinearMap.range_eq_top,(t m r q).2]
end Oka.Grauert.TraceStability
