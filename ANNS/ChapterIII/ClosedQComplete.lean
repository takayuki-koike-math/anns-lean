module

public import ANNS.ChapterIII.ClosedQRestriction
public import ANNS.ChapterIII.ClosedComplexSpace

/-! # ANNS III.2.152. Restricting the original smooth exhaustion to closed complex subspaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.Restriction

open ANNS.ChapterII.Ringed ComplexGeometry ComplexGeometry.AnalyticGeometry
open Plurisubharmonic Plurisubharmonic.Space ComplexTangent Set Filter
open Potentials Oka.Stein Oka.Transfer Oka.Grauert
open scoped Topology ContDiff
variable {R T : LocRingSpC} {a : IsComplexSpace R} {b : IsComplexSpace T}
    {x : R.space} {i : R ⟶ T} {U : Opens R.space} {V : Opens T.space}

open Exhaustion
variable {s : Strength} {q : ℕ} {v : T.space → ℝ}

theorem smooth_pull (a : IsComplexSpace R) (i : R ⟶ T) {l : ℕ∞ω}
    (d : CkOn (base b) l v univ) : CkOn (base a) l (v ∘ i.val.base) univ := by
  intro x _
  obtain ⟨c⟩ := patch_exists a x
  exact (d (i.val.base x) trivial).pull (stable_smooth l)
    (hasLifts (ThickModel.reducedMap a b i) x) c

theorem proper_exhaustion (i : R ⟶ T) (p : IsProperMap i.val.base)
    (e : Exhausts v) : Exhausts (v ∘ i.val.base) := by
  intro c
  refine (p.isCompact_preimage (e c)).of_isClosed_subset isClosed_closure ?_
  exact closure_minimal (fun _ h => subset_closure h)
    (isClosed_closure.preimage i.val.base.hom.continuous)

theorem closed_complete (a : IsComplexSpace R) (p : ClosedEmbedding.Presentation i)
    (h : QComplete b s q) : QComplete a s q := by
  obtain ⟨v,d,e,l⟩ := h
  exact ⟨v ∘ i.val.base,smooth_pull a i d,proper_exhaustion i p.closed.isProperMap e,
    restrict_on a p l⟩

theorem closed_convex (a : IsComplexSpace R) (p : ClosedEmbedding.Presentation i)
    (h : QConvex b s q) : QConvex a s q := by
  obtain ⟨v,d,e,K,k,l⟩ := h
  exact ⟨v ∘ i.val.base,smooth_pull a i d,proper_exhaustion i p.closed.isProperMap e,
    i.val.base ⁻¹' K,p.closed.isProperMap.isCompact_preimage k,restrict_on a p l⟩

theorem ideal_complete (J : DefiningIdeal T) (k : J.IsCoherent) (h : QComplete b s q) :
    QComplete (J.closed_space b k.1) s q :=
  closed_complete _ J.presentation h

theorem ideal_convex (J : DefiningIdeal T) (k : J.IsCoherent) (h : QConvex b s q) :
    QConvex (J.closed_space b k.1) s q :=
  closed_convex _ J.presentation h

theorem proper_weak_complete (a : IsComplexSpace R) (p : IsProperMap i.val.base)
    (h : QComplete b .weak q) : QComplete a .weak q := by
  obtain ⟨v,d,e,l⟩ := h
  refine ⟨v ∘ i.val.base,smooth_pull a i d,proper_exhaustion i p e,?_⟩
  intro x _
  obtain ⟨c⟩ := patch_exists a x
  exact weak_map (l _ trivial) (hasLifts (ThickModel.reducedMap a b i) x) c

end ANNS.ChapterIII.QConvexity.Restriction
