module

public import Oka.FibreDimensionModification

/-! The analytic strict transform over the isomorphism locus and its exact image under a proper modification. -/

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

open Normalize

def strictTransform (f : X ⟶ Y) (D : Set Y) : Set X :=
  closure (f.base ⁻¹' (D ∩ (isoOpen f.hol : Set Y)))

theorem strict_dense (f : X ⟶ Y) (D : Set Y) :
    closure (strictTransform f D ∩ f.base ⁻¹' (isoOpen f.hol : Set Y)) =
      strictTransform f D := by
  refine Subset.antisymm (closure_minimal inter_subset_left isClosed_closure) ?_
  exact _root_.closure_mono fun x hx => ⟨_root_.subset_closure hx,hx.2⟩

theorem strict_single (f : X ⟶ Y) (D : Set Y) (y : Y) (hy : y ∈ isoOpen f.hol) :
    (strictTransform f D ∩ Fiber f.base y).Subsingleton :=
  fun _ ha _ hb => IsoNear.single (u := f.hol) hy ha.2 hb.2

theorem strict_of_subset (f : X ⟶ Y) (a : AnalyticSubset Y.A D) :
    strictTransform f D ⊆ f.base ⁻¹' D :=
  closure_minimal (fun _ hx => hx.1) (a.closed.preimage f.base.hom.continuous)

variable (u : IsModification f.hol)
include u

theorem strict_analytic (a : AnalyticSubset Y.A D) : AnalyticSubset X.A (strictTransform f D) := by
  have e : f.base ⁻¹' (D ∩ (isoOpen f.hol : Set Y)) =
      (f.base ⁻¹' D) \ f.base ⁻¹' {y | ¬ IsoNear f.hol y} := by
    ext x
    change (_ ∧ IsoNear f.hol (f.base x)) ↔ (_ ∧ ¬ ¬ IsoNear f.hol (f.base x))
    simp only [not_not,Set.mem_preimage]
  rw [strictTransform,e]
  exact difference X.atlas (analytic_preimage f.hol a)
    (analytic_preimage f.hol u.analytic_exceptional)

theorem strict_image (D : Set Y) :
    f.base '' strictTransform f D = closure (D ∩ (isoOpen f.hol : Set Y)) := by
  have t := image_preimage_eq (D ∩ (isoOpen f.hol : Set Y)) u.onto
  apply Subset.antisymm
  · rw [← t]
    exact image_closure_subset_closure_image u.proper.continuous
  refine closure_minimal ?_ (u.proper.isClosedMap _ isClosed_closure)
  rw [← t]
  exact Set.image_mono _root_.subset_closure

theorem strict_proper (D : Set Y) :
    IsProperMap (fun x : strictTransform f D => f.base x.val) :=
  u.proper.comp isClosed_closure.isClosedEmbedding_subtypeVal.isProperMap
end Oka.Grauert.AnalyticSpace.FibreDimension
