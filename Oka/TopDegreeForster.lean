module

public import Oka.TopDegreeGeneration
public import Oka.TopDegreeFibreDimensions

/-! Quantitative generation of global cohomology by actual fibre dimensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (b : Bound f M q)
include h m b

theorem bounded_iff (n : ℕ) :
    Forster.BoundedBy ((image f q).obj M) n ↔ ∀ y : Y, Cohomology.dimension f M q y ≤ n :=
  forall_congr' fun y => by rw [rank h m (b y)]

theorem estimate_iff (n : ℕ) :
    Forster.Estimate ((image f q).obj M) n ↔
    (∀ y : Y, Cohomology.dimension f M q y ≤ n) ∧
      ∀ r, 0 < r → r ≤ n → Bounded Y.A {y | r ≤ Cohomology.dimension f M q y} (n-r) := by
  rw [Forster.Estimate,bounded_iff h m b]
  have e : ∀ r, Forster.rankLocus ((image f q).obj M) r =
      {y | r ≤ Cohomology.dimension f M q y} := fun r =>
    Set.ext fun y => by
      simp only [Forster.rankLocus,Set.mem_ofPred_eq,rank h m (b y)]
  simp only [e]

include S

theorem generators (a : Bounded X.A (moduleSupport M) (d+q))
    (l : ∀ y : Y, Cohomology.dimension f M q y ≤ n) :
    ∃ s : Fin (n+d) → ↥(Cohomology.H X M q), Spans f s :=
  (exists_spanning S h m).mpr
    (Forster.generators_on_support S (on_support f h m q) (FibreDimension.higher_bound h m a)
      ((bounded_iff h m b n).mpr l))

theorem generators_stratified (l : ∀ y : Y, Cohomology.dimension f M q y ≤ n)
    (a : ∀ r, 0 < r → r ≤ n → Bounded Y.A {y | r ≤ Cohomology.dimension f M q y} (n-r)) :
    ∃ s : Fin n → ↥(Cohomology.H X M q), Spans f s :=
  (exists_spanning S h m).mpr
    (Forster.generators_of_estimate S (on_support f h m q) ((estimate_iff h m b n).mpr ⟨l,a⟩))

theorem finite_iff (a : Bounded X.A (moduleSupport M) (d+q)) :
    let _ := over f M q
    Module.Finite (Coeff Y.R ⊤) ↥(Cohomology.H X M q) ↔
      ∃ n : ℕ, ∀ y : Y, Cohomology.dimension f M q y ≤ n := by
  let _ := over f M q
  dsimp only
  rw [Module.finite_def,Submodule.fg_iff_exists_fin_generating_family]
  exact (exists_congr fun _ => exists_spanning S h m).trans
    ((Forster.finite_iff_on_support S (on_support f h m q)
      (FibreDimension.higher_bound h m a)).trans (exists_congr fun n => bounded_iff h m b n))
end Oka.Grauert.AnalyticSpace.TopDegree
