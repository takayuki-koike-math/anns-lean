module

public import Oka.FibreDimensionSection
public import Oka.AnalyticSpaceTerminal
public import Oka.AnalyticSpaceAdicPoint
public import Oka.AnalyticSpaceImmersionKernel
public import Oka.AnalyticSpaceGraph

/-! The ideal of a section on each fibre is the ideal of its distinguished point, also for every thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}

theorem section_pull (e : s ≫ p = 𝟙 X) (sq : IsPullback j g p (pointIn x))
    (l : j.base z = s.base x) :
    IsPullback (pointIn z) (pointIn x) j s := by
  have h : pointIn z ≫ j = pointIn x ≫ s := reduced_ext fun _ => l
  apply IsPullback.of_right _ h sq.flip
  rw [e,toPoint_unique (pointIn z ≫ g) (𝟙 pt)]
  exact IsPullback.of_id_fst

theorem inverse_neighbourhood (P : ClosedIdeal W) (j : U ⟶ W) (n : ℕ) :
    (FibreDimension.neighbourhood P n).inverse j = FibreDimension.neighbourhood (P.inverse j) n := by
  apply ClosedIdeal.ext
  intro u
  exact Ideal.map_pow (j.stalkMap u) (P.ideal (j.base u)) _

abbrev sectionIdeal (e : s ≫ p = 𝟙 X) : ClosedIdeal W :=
  (ClosedImmersion.of_retraction e).defining

theorem point_pull (e : s ≫ p = 𝟙 X) (sq : IsPullback j g p (pointIn x))
    (l : j.base z = s.base x) :
    (sectionIdeal e).inverse j = pointIdeal z :=
  ((ClosedImmersion.of_retraction e).defining_pullback (section_pull e sq l)).symm

theorem thick_pull (e : s ≫ p = 𝟙 X) (sq : IsPullback j g p (pointIn x))
    (l : j.base z = s.base x) (n : ℕ) :
    (FibreDimension.neighbourhood (sectionIdeal e) n).inverse j = thickPoint z n := by
  rw [inverse_neighbourhood,point_pull e sq l]
  rfl

theorem finite_section (e : s ≫ p = 𝟙 X) : ProperInjective p (sectionIdeal e) :=
  section_restricted s e
end Oka.Grauert.AnalyticSpace.PrincipalParts
