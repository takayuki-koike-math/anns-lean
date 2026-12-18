module

public import Oka.FibreDimensionJumpRestriction
public import Oka.FibreDimensionClosed
public import Oka.AnalyticSpaceBaseFibre
public import Oka.AnalyticSpaceOpenIso

/-! The local dimension of the fibre of any analytic subset is invariant under every analytic base change. -/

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

theorem cartesian_dimension (a : AnalyticSubset X.A E) (w : W) :
    localDim W.A ((j.base ⁻¹' E) ∩ fibreSet g w) w =
      localDim X.A (E ∩ fibreSet f (j.base w)) (j.base w) := by
  let z := g.base w
  let s := BaseChange.section_pullback sq z
  let t := fibre_isPullback f (i.base z)
  let e := IsPullback.isoIsPullback X pt s t
  let p := onFibre g z w rfl
  have eq : e.hom ≫ (closedFibre f (i.base z)).inclusion =
      (closedFibre g z).inclusion ≫ j := IsPullback.isoIsPullback_hom_fst X pt s t
  have l : e.hom.base ⁻¹' ((closedFibre f (i.base z)).inclusion.base ⁻¹' E) =
      (closedFibre g z).inclusion.base ⁻¹' (j.base ⁻¹' E) := by
    ext u
    exact Iff.of_eq (congrArg (fun x => x ∈ E) (base_apply eq u))
  have v := open_preimage _ (OpenImmersion.of_iso e)
    (analytic_preimage (closedFibre f (i.base z)).inclusion.hol a) p
  rw [l,closed_preimage _ (analytic_preimage j.hol a),closed_preimage _ a,
    fibre_locus,fibre_locus,inter_comm,inter_comm _ E] at v
  have r : (closedFibre f (i.base z)).inclusion.base (e.hom.base p) = j.base w :=
    base_apply eq p
  rw [r,show i.base z = f.base (j.base w) from (base_apply sq.w w).symm] at v
  exact v
end Oka.Grauert.AnalyticSpace.FibreDimension
