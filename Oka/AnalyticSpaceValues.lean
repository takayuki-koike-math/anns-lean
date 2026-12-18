module

public import Oka.AnalyticSpaceCategory
public import Oka.EvaluatedThick

/-! Holomorphic morphisms described by ring pullbacks on opens, with pointwise and scalar compatibility. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

abbrev evaluations (X : AnalyticSpace) : Evaluated X.R := Evaluated.ofThick X.T

theorem Hom.values (f : X ⟶ Y) : Evaluated.Values X.evaluations Y.evaluations f.lift.σ :=
  Evaluated.values f.lift

theorem Hom.constants (f : X ⟶ Y) (z : ℂ) :
    pull f.lift.σ ⊤ (Y.scalars z) = X.scalars z :=
  (preserves_iff f.lift).mp f.linear z

def ofValues (f : TopCat.of X ⟶ TopCat.of Y) (σ : Y.R ⟶ Evaluated.direct X.R f)
    (e : Evaluated.Values X.evaluations Y.evaluations σ)
    (c : ∀ z, pull σ ⊤ (Y.scalars z) = X.scalars z) : X ⟶ Y :=
  ⟨f,e.hol,e.lift,(preserves_iff _).mpr c⟩

theorem Hom.section_ext {f g : X ⟶ Y} (e : ∀ x, f.base x = g.base x)
    (d : ∀ (U : Opens Y) (i : pre f.base U ≤ pre g.base U) (s : Coeff Y.R U),
      pull f.lift.σ U s = ρ X.R i (pull g.lift.σ U s)) : f = g := by
  apply Hom.ext e
  intro x U h k s
  let i : pre f.base U ≤ pre g.base U := fun z hz =>
    show g.base z ∈ U by rw [← e z]; exact hz
  refine (pullAt_germ f.lift x h s).trans ?_
  rw [d U i s,StalkRing.restrict]
  exact (pullAt_germ g.lift x k s).symm

theorem pull_of_eq {f g : X ⟶ Y} (e : f = g)
    (U : Opens Y) (i : pre f.base U ≤ pre g.base U) (s : Coeff Y.R U) :
    pull f.lift.σ U s = ρ X.R i (pull g.lift.σ U s) := by
  subst g
  exact (ρ_id _).symm

theorem Hom.reindex (g : X ⟶ Y) (f : TopCat.of X ⟶ TopCat.of Y) (e : f = g.base) :
    ∃ σ : Y.R ⟶ Evaluated.direct X.R f, Evaluated.Values X.evaluations Y.evaluations σ ∧
      (∀ z, pull σ ⊤ (Y.scalars z) = X.scalars z) ∧
      ∀ (U : Opens Y) (i : pre f U ≤ pre g.base U) (s : Coeff Y.R U),
        pull σ U s = ρ X.R i (pull g.lift.σ U s) := by
  subst f
  exact ⟨g.lift.σ,g.values,g.constants,fun U i s => pull_of_eq rfl U i s⟩

theorem epi_of_injective (f : X ⟶ Y) (t : Function.Surjective f.base)
    (h : ∀ P, Function.Injective (pull f.lift.σ P)) : Epi f where
  left_cancellation := by
    intro Z u v e
    apply Hom.section_ext
    · intro y
      obtain ⟨x,rfl⟩ := t y
      exact base_apply e x
    intro P i s
    apply h
    rw [← pull_res]
    exact pull_of_eq e P (pre_le f.base i) s
end Oka.Grauert.AnalyticSpace
