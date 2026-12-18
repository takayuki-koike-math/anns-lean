module

public import Oka.FibreDimensionLevel

/-! The dimension of the q-th fibre jump locus drops by at least q, first over a Stein target. -/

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

theorem stein_jump_bound (H : IsStein Y.A) (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (b : Bounded X.A E (n+q)) :
    Bounded Y.A (jumpOn f E q) n := by
  induction n generalizing E with
  | zero =>
    rw [zero_add] at b
    apply by_components a h
    intro F c y hy
    obtain ⟨x,l,e⟩ := hy
    have hy : y ∈ jumpOn f F q := ⟨x,l,e⟩
    have w := constant_of_maximal c.1.1 c.1.2.1 (b.subset c.1.2.2) l
    exact constant_jump f w q 0 y hy
  | succ n ih =>
    apply by_components a h
    intro F c y hy
    by_cases t : ∀ z ∈ F, f.base z = y
    · exact constant_jump f t q (n+1) y hy
    push Not at t
    obtain ⟨z,hz,v⟩ := t
    obtain ⟨s,hs⟩ := H.separate _ _ v
    let D := {u | Y.A.val s u = Y.A.val s y}
    have d : AnalyticSubset Y.A D := level Y.atlas s _
    have g := AnalyticSets.inter c.1.1 (analytic_preimage f.hol d)
    have w : F ∩ f.base ⁻¹' D ⊂ F := ⟨inter_subset_left,fun i => hs (i hz).2⟩
    have k : Bounded X.A F (n+q+1) := by rw [show n+q+1 = n+1+q by omega]; exact b.subset c.1.2.2
    have l := proper_subset h c.1.1.closed c.1.2.2
    have j := ih g (proper_subset l g.closed inter_subset_left)
      (proper_bound X.atlas c.1.1 c.1.2.1 k g w)
    rw [jump_inter] at j
    have r := level_lower Y.atlas (jumpOn_analytic f c.1.1 l q) s hy
    rw [Nat.cast_succ]
    exact r.trans (add_le_add_left (j y ⟨hy,rfl⟩) 1)
end Oka.Grauert.AnalyticSpace.FibreDimension
