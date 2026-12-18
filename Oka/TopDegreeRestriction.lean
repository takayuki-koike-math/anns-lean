module

public import Oka.TopDegreeSpecialization
public import Oka.AnalyticSpaceCohomologyFunctions
public import Oka.LerayComparison
public import Oka.LerayValues
public import Oka.ForsterFibrePrescription

/-! From global sheaf cohomology to analytic fibre cohomology via the Leray edge and specialization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

variable (f M q)

def edge : ↥(Cohomology.H X M q) →ₗ[ℂ] ↥(Cohomology.globalSections Y ((image f q).obj M)) :=
  { toFun := fun v => Leray.edge f.lift.σ M q v
    map_add' := fun x y => map_add (Leray.edge f.lift.σ M q) x y
    map_smul' := fun c x => by
      have t := Leray.edge_smul f.lift.σ q (M := M) (Y.scalars c) x
      rw [f.constants] at t
      exact t }

def evaluate (y : Y) : ↥(Cohomology.H X M q) →ₗ[ℂ] ↥(Cohomology.group f M q y) :=
  (Cohomology.beta f M q y).comp
    ((Leray.value Y.T Y.scalars ((image f q).obj M) y).comp (edge f M q))

theorem value_eq {V : AnalyticSpace} {N : SheafOfModules.{0} V.R} (v : ↥(Cohomology.globalSections V N))
    (y : V) : Leray.value V.T V.scalars N y v = Forster.fibreValue (M := N) v y := rfl

theorem evaluate_apply (y : Y) (v : ↥(Cohomology.H X M q)) :
    evaluate f M q y v =
      Cohomology.beta f M q y (Forster.fibreValue (M := (image f q).obj M) (edge f M q v) y) :=
  (LinearMap.comp_apply _ _ _).trans
    (congrArg (Cohomology.beta f M q y)
      ((LinearMap.comp_apply _ _ _).trans (value_eq (edge f M q v) y)))

variable {f M q}
open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)

include S h m

theorem bijective_edge (q : ℕ) : Function.Bijective (edge f M q) :=
  Leray.bijective q f.lift X.atlas Y.atlas S h m

def leray (q : ℕ) :
    ↥(Cohomology.H X M q) ≃ₗ[ℂ] ↥(Cohomology.globalSections Y ((image f q).obj M)) :=
  LinearEquiv.ofBijective _ (bijective_edge S h m q)
end Oka.Grauert.AnalyticSpace.TopDegree
