module

public import Oka.GenericCohomologyIrreducible
public import Oka.ConstructibleReducedTest
public import Oka.TopDegreeTransport

/-! The entire sequence of actual fibre cohomology dimensions is constructible, without flatness or reducedness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness AnalyticSets Constructible
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}

def numbers (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) (q : ℕ) : ℕ :=
  dimension f M q y

theorem numbers_pull (h : ProperSupport f.base M) (sq : IsPullback j g f i) (z : Z) :
    numbers g ((BaseChange.pull j).obj M) z = numbers f M (i.base z) :=
  funext fun q => TopDegree.dimension_pull h sq q z

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem stratified : Stratified Y (numbers f M) := by
  apply Constructible.of_reduced
  intro Z i _ r b
  let sq := FibreProduct.canonical f i
  have p := BaseChange.proper_module sq h
  have c := BaseChange.coherent_pull (pullback.fst f i) m
  obtain ⟨a,_,l,u⟩ := irreducible p c r b
  refine ⟨a,_,analytic p c,l,?_⟩
  intro z t
  exact (numbers_pull h sq z).symm.trans (u z t)

theorem finite_profiles {K : Set Y} (k : IsCompact K) :
    (numbers f M '' K).Finite :=
  (stratified h m).finite k

theorem test (P : (ℕ → ℕ) → Prop) : OnCompacts Y {y | P (numbers f M y)} :=
  (stratified h m).test P

theorem level (q r : ℕ) : OnCompacts Y {y | r ≤ dimension f M q y} :=
  test h m fun v => r ≤ v q

theorem vanishing (q : ℕ) : OnCompacts Y {y | dimension f M q y = 0} :=
  test h m fun v => v q = 0

theorem all_vanishing : OnCompacts Y {y | ∀ q, dimension f M q y = 0} :=
  test h m fun v => ∀ q, v q = 0
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
