module

public import Oka.AnalyticPullbackProjections
public import Oka.GrauertProperSupport

/-! Local compactness, analytic atlas of the reduction, and coherence of the full quotient structure sheaf. -/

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

variable [LocallyCompactSpace X] [LocallyCompactSpace Z]
include b

theorem locally_compact : LocallyCompactSpace (space u v a c) :=
  AnalyticEqualizer.locally_compact (alongLeft u a c) (alongRight v a c)
    (Cartesian.atlas a c) b

variable [T2Space X] [T2Space Z] [SecondCountableTopology X] [SecondCountableTopology Z]

theorem atlas : Atlas (reduced u v a c) :=
  AnalyticEqualizer.atlas (alongLeft u a c) (alongRight v a c) (Cartesian.atlas a c) b

theorem coherent : Coherent (sheaf u v a c) (SheafOfModules.unit (sheaf u v a c)) :=
  AnalyticEqualizer.coherent (alongLeft u a c) (alongRight v a c) (Cartesian.atlas a c) b

theorem coherent_iff (M : SheafOfModules.{0} (sheaf u v a c)) :
    Coherent (sheaf u v a c) M ↔
      Coherent (product a c).R (push (inclusion u v a c b).σ M) :=
  AnalyticEqualizer.coherent_iff (alongLeft u a c) (alongRight v a c) (Cartesian.atlas a c) b M

theorem grauert (M : SheafOfModules.{0} (sheaf u v a c))
    (hm : Coherent (sheaf u v a c) M) (hf : ProperSupport (second u v a c) M) (q : ℕ) :
    Coherent C.R (((direct (vertical u v a c b).σ).rightDerived q).obj M) := by
  let _ := locally_compact u v a c b
  exact Grauert.grauert_on_support (vertical u v a c b)
    (atlas u v a c b) c hf hm q
end Oka.Grauert.AnalyticPullback
