module

public import Oka.AnalyticPullbackSpace

/-! Both projections on stalks and the commutative square on actual sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)

theorem first_stalk (p : space u v a c) (s : baseStalk A p.val.1) :
    pullAt (topMap u v a c b) p s =
      quotient u v a c b p (onStalk (fstMap a c) p.val s) :=
  (inclusion u v a c b).comp_stalk (liftReduced (fstMap a c)) p s

theorem second_stalk (p : space u v a c) (s : baseStalk C p.val.2) :
    pullAt (vertical u v a c b) p s =
      quotient u v a c b p (onStalk (sndMap a c) p.val s) :=
  (inclusion u v a c b).comp_stalk (liftReduced (sndMap a c)) p s

omit [T2Space Y] in
theorem includeOpen (U : Opens Y) :
    pre (second u v a c) (pre r U) ≤ pre (first u v a c) (pre f U) :=
  fun p h => show f (first u v a c p) ∈ U from by rw [square_points]; exact h

theorem square_sections (U : Opens Y) (s : Coeff B.R U) :
    ρ (sheaf u v a c) (includeOpen u v a c U)
      (pull (topMap u v a c b).σ (pre f U) (pull u.ringMap U s)) =
    pull (vertical u v a c b).σ (pre r U) (pull v.ringMap U s) :=
  AnalyticEqualizer.equalizes (alongLeft u a c) (alongRight v a c) (Cartesian.atlas a c) b U s

abbrev constants : ℂ →+* Coeff (sheaf u v a c) ⊤ :=
  ClosedQuotient.constants (unthick (product a c)) (ideal u v a c)
    (Cartesian.atlas a c).scalars (space u v a c)
end Oka.Grauert.AnalyticPullback
