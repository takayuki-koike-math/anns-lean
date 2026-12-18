module

public import Oka.FibreDimensionSteinJump
public import Oka.AnalyticSpaceOpenBase
public import Oka.AnalyticSpaceBaseArtin

/-! The jump locus and its analytic dimension can be studied on an arbitrary open cover of the target. -/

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

open BaseChange
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y}

theorem jump_univ (f : X ⟶ Y) (q : ℕ) : jumpOn f univ q = jump f q := by
  have e : onSet f univ q = stratum f q := by
    ext x
    change (x ∈ univ ∧ (q : _) ≤ localDim X.A (univ ∩ fibreSet f x) x) ↔ q ≤ dimension f x
    rw [univ_inter,and_iff_right (mem_univ _)]
    rfl
  rw [jumpOn,e,jump]

theorem open_source (sq : IsPullback j g f i) (o : OpenImmersion i) (w : W) :
    dimension g w = dimension f (j.base w) := by
  have e : fibreSet g w = fibreSet (g ≫ i) w := by
    ext a
    exact ⟨fun t => congrArg i.base t,fun t => o.embedding.injective t⟩
  have l : dimension g w = dimension (g ≫ i) w := congrArg (fun E => localDim W.A E w) e
  rw [l,← sq.w]
  exact open_dimension _ (o.stable sq) _ w

theorem open_jump (sq : IsPullback j g f i) (o : OpenImmersion i) (q : ℕ) :
    jump g q = i.base ⁻¹' jump f q := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨j.base w,?_,base_apply sq.w w⟩
    exact (show q ≤ dimension g w from hw).trans (open_source sq o w).le
  rintro ⟨x,hx,e⟩
  obtain ⟨w,r⟩ := (BaseChange.bijective sq z).2 ⟨x,e⟩
  have jx : j.base w.val = x := congrArg Subtype.val r
  refine ⟨w.val,?_,w.property⟩
  change q ≤ dimension g w.val
  rw [open_source sq o,jx]
  exact hx

theorem open_bound_of (o : OpenImmersion j) (b : Bounded X.A univ n) :
    Bounded W.A univ n := fun x _ =>
  (open_preimage j o (analytic_univ X.A) x).le.trans (b _ (mem_univ _))
end Oka.Grauert.AnalyticSpace.FibreDimension
