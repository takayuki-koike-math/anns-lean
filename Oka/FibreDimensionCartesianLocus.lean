module

public import Oka.FibreDimensionCartesian

/-! Source and target dimension strata and fibre bounds commute with arbitrary pullbacks, even without properness. -/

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
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y}

variable (sq : IsPullback j g f i)
include sq

theorem onSet_pull (a : AnalyticSubset X.A E) (q : ℕ) :
    onSet g (j.base ⁻¹' E) q = j.base ⁻¹' onSet f E q := by
  ext w
  simp only [onSet,Set.mem_preimage,Set.mem_ofPred_eq,cartesian_dimension sq a]

theorem jumpOn_pull (a : AnalyticSubset X.A E) (q : ℕ) :
    jumpOn g (j.base ⁻¹' E) q = i.base ⁻¹' jumpOn f E q := by
  rw [jumpOn,onSet_pull sq a,jumpOn]
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨j.base w,hw,base_apply sq.w w⟩
  rintro ⟨x,hx,e⟩
  obtain ⟨w,r⟩ := (BaseChange.bijective sq z).2 ⟨x,e⟩
  have jx : j.base w.val = x := congrArg Subtype.val r
  exact ⟨w.val,show j.base w.val ∈ onSet f E q from jx.symm ▸ hx,w.property⟩

theorem bounded_pull (a : AnalyticSubset X.A E) (z : Z) (q : ℕ) :
    Bounded W.A ((j.base ⁻¹' E) ∩ Fiber g.base z) q ↔
      Bounded X.A (E ∩ Fiber f.base (i.base z)) q := by
  rw [← not_jumpOn _ (analytic_preimage j.hol a),← not_jumpOn _ a,jumpOn_pull sq a]
  rfl

theorem cartesian_source (w : W) : dimension g w = dimension f (j.base w) := by
  simpa only [dimension,Set.preimage_univ,Set.univ_inter] using
    cartesian_dimension sq (analytic_univ X.A) w

theorem cartesian_jump (q : ℕ) : jump g q = i.base ⁻¹' jump f q := by
  simpa only [Set.preimage_univ,jump_univ] using jumpOn_pull sq (analytic_univ X.A) q
end Oka.Grauert.AnalyticSpace.FibreDimension
