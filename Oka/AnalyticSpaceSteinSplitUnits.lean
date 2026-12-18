module

public import Oka.AnalyticSpaceSplitFirstVertical
public import Oka.AnalyticSpaceSteinCoherentUnit

/-! Splitting a coherent sheaf on the base tests the unit of the first Stein morphism on its pullback by the finite morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinChange
variable {X Y P Z : AnalyticSpace} {f : X ⟶ Y} {q : X ⟶ P} {d : P ⟶ Y}
variable (h : IsSteinFactorization f q d)

open BaseChange
variable {M : SheafOfModules.{0} Y.R} (m : Coherent Y.R M)
include h

theorem split_mono :
    Mono (BaseChange.comparison f (Split.proj m) 0 (functions X)) ↔
      Mono (Ringed.unit q.lift.σ ((BaseChange.pull d).obj M)) := by
  obtain rfl := h.factor.symm
  let n := Split.back_coherent m d
  let s := (Split.cartesian n q).flip
  let t := (Split.cartesian m d).flip
  refine ((canonical_tests (s.paste_vert t) 0
    (properSupport_of_proper h.source_proper _) X.coherent).1).symm.trans ?_
  refine (pasted_mono s t (functions X) h.proper h.finite
    (ProperImage.coherent q h.projection.proper)).trans ?_
  exact (SteinProjection.change_mono s h.projection).trans
    (Split.map_unit_mono (Split.back_coherent n q) n q (Ringed.unit q.lift.σ _) h.projection)

theorem split_epi :
    Epi (BaseChange.comparison f (Split.proj m) 0 (functions X)) ↔
      Epi (Ringed.unit q.lift.σ ((BaseChange.pull d).obj M)) := by
  obtain rfl := h.factor.symm
  let n := Split.back_coherent m d
  let s := (Split.cartesian n q).flip
  let t := (Split.cartesian m d).flip
  refine ((canonical_tests (s.paste_vert t) 0
    (properSupport_of_proper h.source_proper _) X.coherent).2.1).symm.trans ?_
  refine (pasted_epi s t (functions X) h.proper h.finite
    (ProperImage.coherent q h.projection.proper)).trans ?_
  exact (SteinProjection.change_epi s h.projection).trans
    (Split.map_unit_epi (Split.back_coherent n q) n q (Ringed.unit q.lift.σ _) h.projection)

theorem split_iso :
    IsIso (BaseChange.comparison f (Split.proj m) 0 (functions X)) ↔
      IsIso (Ringed.unit q.lift.σ ((BaseChange.pull d).obj M)) := by
  obtain rfl := h.factor.symm
  let n := Split.back_coherent m d
  let s := (Split.cartesian n q).flip
  let t := (Split.cartesian m d).flip
  refine ((canonical_tests (s.paste_vert t) 0
    (properSupport_of_proper h.source_proper _) X.coherent).2.2).symm.trans ?_
  refine (pasted_iso s t (functions X) h.proper h.finite
    (ProperImage.coherent q h.projection.proper)).trans ?_
  refine (SteinProjection.change_iff s h.projection).trans ?_
  exact (Split.stein_iff (Split.back_coherent n q) n q (Ringed.unit q.lift.σ _)).trans
    ⟨And.right,fun a => ⟨h.projection,a⟩⟩
end SteinChange
end Oka.Grauert.AnalyticSpace
