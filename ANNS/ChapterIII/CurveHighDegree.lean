module

public import ANNS.ChapterIII.CurveRiemannRochFormula
public import ANNS.ChapterIII.CurveMeromorphicSection
public import ANNS.ChapterIII.CurvePointSequence

/-! # ANNS Exercise III.2 and (220). Negative and high degrees, and the dimension of the complete linear system -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

attribute [local instance] carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]
variable {M : Mod A.object} (m : Modules.Invertible M)

theorem effective_nonneg (D : Weil.Divisor A.object) (hD : Weil.Effective D) :
    0 ≤ algebraicDegree b (lineOf A.manifold D) := by
  rw [divisor_value]
  exact Finset.sum_nonneg (fun P _ => hD P)

theorem nonneg (s : (sections A.object).obj M) (hs : s ≠ 0) :
    0 ≤ algebraicDegree b (lineClass M m) := by
  let _ : PreconnectedSpace A.object.space := inferInstanceAs (PreconnectedSpace X)
  obtain ⟨D,hD,e⟩ := Section.effective_class s hs A.manifold m
  exact e ▸ effective_nonneg b D hD

theorem negative (L : Picard.Classes A.object) (hl : algebraicDegree b L < 0) :
    hZero A.object L = 0 := by
  revert hl
  refine Quotient.inductionOn L ?_
  rintro ⟨N,n⟩ hl
  have hv (s : (sections A.object).obj N) : s = 0 :=
    by_contra fun he => (not_le.mpr hl) (nonneg b n s he)
  exact (Scalar.zero_iff _ _ (finite_pair b n).1).mpr
    ⟨fun s t => (hv s).trans (hv t).symm⟩

theorem dual_zero (L : Picard.Classes A.object)
    (hl : 2 * (genus A : ℤ) - 2 < algebraicDegree b L) :
    hZero A.object (canonicalClass b - L) = 0 := by
  apply negative b
  rw [map_sub,canonical_degree]
  exact sub_neg.mpr hl

theorem high_degree (hl : 2 * (genus A : ℤ) - 2 < algebraicDegree b (lineClass M m)) :
    IsZero ((first A.object).obj M) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply (Scalar.zero_iff _ _ (finite_pair b m).2).mp
  rw [dual_sections b m,dual_zero b _ hl]

theorem linear_system (L : Picard.Classes A.object)
    (hl : 2 * (genus A : ℤ) - 2 < algebraicDegree b L) :
    (hZero A.object L : ℤ) = algebraicDegree b L + 1 - genus A := by
  rw [← riemann_roch b,dual_zero b _ hl,Nat.cast_zero,sub_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex