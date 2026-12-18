module

public import Oka.FibreDimensionExceptional

/-! Higher direct images supported on the exceptional locus, with a strict dimension drop. -/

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

variable {M : SheafOfModules.{0} X.R}

theorem support_in (h : IsProperMap (fun x : E => f.base x.val))
    (m : Coherent X.R M) (i : moduleSupport M ⊆ E) (q : ℕ) :
    moduleSupport ((image f q).obj M) ⊆ jumpOn f E q := by
  have p : ProperSupport f.base M := proper_subset h
    (support_analytic_thickening X.T X.atlas m).closed i
  exact (support_bound p m q).trans (Set.image_mono (onSet_mono f i q))

theorem higher_exceptional (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (m : Coherent X.R M) (i : moduleSupport M ⊆ E)
    (b : Bounded X.A E (n+q+1)) (v : ¬ f.base '' E ⊆ jumpOn f E q) :
    Bounded Y.A (moduleSupport ((image f q).obj M)) n :=
  (exceptional_bound a r h b v).subset (support_in h m i q)

theorem higher_excess (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (m : Coherent X.R M) (i : moduleSupport M ⊆ E)
    (u : Bounded X.A E (n+(k+1)+1+q)) (v : PureDim Y.A (f.base '' E) (n+(k+1)+1)) :
    Bounded Y.A (moduleSupport ((image f (q+(k+1))).obj M)) n :=
  (excess_bound a r h u v).subset (support_in h m i _)

theorem generically_finite_bound (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (m : Coherent X.R M) (i : moduleSupport M ⊆ E)
    (u : Bounded X.A E (n+q+1)) (v : ∃ y ∈ f.base '' E, (E ∩ Fiber f.base y).Finite)
    (p : 0 < q) :
    Bounded Y.A (moduleSupport ((image f q).obj M)) n := by
  obtain ⟨y,hy,l⟩ := v
  have c := AnalyticSets.inter a (analytic_fibre f.hol Y.atlas y)
  have t := (compact_zero c l.isCompact).mpr l
  exact higher_exceptional a r h m i u fun j =>
    (not_jumpOn f a y 0).mpr t (jump_mono f E p (j hy))
end Oka.Grauert.AnalyticSpace.FibreDimension
