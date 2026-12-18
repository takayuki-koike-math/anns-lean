module

public import Oka.FibreDimensionTypical

/-! Generic pure fibres with the expected dimension, on both the target and the source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem dense_target (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (u : Bounded X.A E (n+q)) (v : PureDim Y.A (f.base '' E) n) :
    closure (f.base '' E \ jumpOn f E (q+1)) = f.base '' E :=
  (Components.image_irreducible f.hol r).dense Y.atlas
    (remmert_on_subset f.hol X.atlas Y.atlas a h) (jumpOn_analytic f a h _)
    (excess a h u v r.1).2

theorem dense_source (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (u : Bounded X.A E (n+q)) (v : PureDim Y.A (f.base '' E) n) :
    closure (E \ f.base ⁻¹' jumpOn f E (q+1)) = E :=
  r.dense X.atlas a (analytic_preimage f.hol (jumpOn_analytic f a h _))
    (fun i => (excess a h u v r.1).2 (image_subset_iff.mpr i))

theorem general_fibre (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (u : PureDim X.A E (n+q)) (v : Bounded Y.A (f.base '' E) n)
    (hy : y ∉ jumpOn f E (q+1)) :
    PureDim X.A (E ∩ Fiber f.base y) q :=
  u.fibre_pure X.atlas Y.atlas f.hol a
    (remmert_on_subset f.hol X.atlas Y.atlas a h) (mapsTo_image f.base E) v
    ((not_jumpOn f a y q).mp hy)

/-- The generic dimension is attained simultaneously at every point of every
nonexceptional fibre. Both exceptional sets have dense relative complements. -/
theorem generic (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) :
    ∃ n q : ℕ, PureDim X.A E (n+q) ∧ PureDim Y.A (f.base '' E) n ∧
      onSet f E q = E ∧
      AnalyticSubset Y.A (jumpOn f E (q+1)) ∧
      closure (f.base '' E \ jumpOn f E (q+1)) = f.base '' E ∧
      closure (E \ f.base ⁻¹' jumpOn f E (q+1)) = E ∧
      ∀ y ∈ f.base '' E \ jumpOn f E (q+1), PureDim X.A (E ∩ Fiber f.base y) q := by
  obtain ⟨n,q,u,v⟩ := dimensions a r h
  exact ⟨n,q,u,v,all_lower a h u v.bounded,jumpOn_analytic f a h _,
    dense_target a r h u.bounded v,dense_source a r h u.bounded v,
    fun _ hy => general_fibre a h u v.bounded hy.2⟩
end Oka.Grauert.AnalyticSpace.FibreDimension
