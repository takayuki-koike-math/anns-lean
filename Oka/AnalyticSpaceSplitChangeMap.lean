module

public import Oka.AnalyticSpaceSplitChangeComparison

/-! For Stein projections on both bases the comparison on the nilpotent coordinate is exactly ordinary cohomology and base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension


namespace Split
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M : SheafOfModules.{0} X.R} (m : Coherent X.R M) (h : SteinProjection f)

variable (l : SteinProjection g)

abbrev compareDirect :
    middle (back_coherent m j) g l.proper ⟶
      space (back_coherent (direct_coherent m f h.proper) k) :=
  comparison sq m h (factorization (back_coherent m j) g l)

theorem compareDirect_eq :
    compareDirect sq m h l = map (direct_coherent (back_coherent m j) g l.proper)
      (back_coherent (direct_coherent m f h.proper) k) (𝟙 Z) (BaseChange.ordinary sq M) := by
  let _ := (first_stein (back_coherent m j) g l).epi
  apply (cancel_epi (first (back_coherent m j) g l.proper)).mp
  rw [compareDirect,comparison,SteinChange.triangle,changed_first_eq sq m h]
  refine Hom.section_ext (fun _ => rfl) ?_
  intro U i s
  exact (ρ_id _).symm

theorem compareDirect_base (x : Z) : (compareDirect sq m h l).base x = x :=
  base_apply (compareDirect_eq sq m h l) x

theorem compareDirect_pre (U : Opens Z) : pre (compareDirect sq m h l).base U ≤ U := by
  intro x t
  change (compareDirect sq m h l).base x ∈ U at t
  rw [compareDirect_base] at t
  exact t

theorem compareDirect_formula (U : Opens Z)
    (x : Pair Z.T ((BaseChange.pull k).obj (push f.lift.σ M)) U) :
    pull (compareDirect sq m h l).lift.σ U x =
      ρ (middle (back_coherent m j) g l.proper).R (compareDirect_pre sq m h l U)
        (make Z.T (push g.lift.σ ((BaseChange.pull j).obj M)) x.fst
          (action (BaseChange.ordinary sq M) U x.snd)) :=
  pull_of_eq (compareDirect_eq sq m h l) U (compareDirect_pre sq m h l U) x

theorem compareDirect_iso :
    IsIso (compareDirect sq m h l) ↔ IsIso (BaseChange.change sq 0 M) :=
  (comparison_iso_iff sq m h (factorization (back_coherent m j) g l)).trans
    ⟨And.right,fun i => ⟨l,i⟩⟩
end Split
end Oka.Grauert.AnalyticSpace
