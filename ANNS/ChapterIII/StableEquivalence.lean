module

public import ANNS.ChapterIII.StableCriterion
public import ANNS.ChapterIII.StableExtract

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Stages

variable {b : Stages R W}

theorem Stabilizes.exhausts (s : b.Stabilizes) (h : b.Finishes) : b.Exhausts := by
  intro K hk
  let := b.start.target.hausdorff
  let := remark_2_30 b.start.target
  obtain ⟨L,hL,hi,_⟩ := exists_compact_between hk isOpen_univ (subset_univ _)
  let V : Opens R.space := ⟨interior L,isOpen_interior⟩
  have hv : IsCompact (closure (V : Set R.space)) :=
    hL.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hL.isClosed)
  obtain ⟨n,hn,B,hs,a⟩ := ((h V hv).and_eventually (s L hL)).exists
  refine ⟨V,hi,n,B,?_,a.choose.analytic,a.controls (hs.trans (preimage_mono sdiff_subset)),hn⟩
  intro x hx
  exact ⟨(hs hx).1,fun e => (hs hx).2 (interior_subset e)⟩

theorem exhausts_iff (b : Stages R W) : b.Exhausts ↔ b.Stabilizes ∧ b.Finishes :=
  ⟨fun h => ⟨h.stabilizes,h.finishes⟩,fun h => h.1.exhausts h.2⟩

/-- It suffices to exhibit the finite-stage witnesses on any cofinal
family of compact sets. Their chosen nice stages need not be increasing. -/
theorem exhausts_of_cofinal {ι : Type*} (K : ι → Set R.space)
    (hc : ∀ L : Set R.space, IsCompact L → ∃ i, L ⊆ K i)
    (h : ∀ i, b.DoneOn (K i)) : b.Exhausts := by
  intro L hl
  obtain ⟨i,hi⟩ := hc L hl
  exact (h i).mono hi

end Stages

/-- III.2.72 in terms of one finite-stage witness on each compact set.
All witnesses use the same global sequence of blowups. -/
theorem resolved_iff_exhausts :
    Parallel.Resolved R ↔ ∃ b : Stages R (singular R), b.Exhausts := by
  rw [resolved_iff_stages]
  exact exists_congr fun b => b.exhausts_iff.symm

theorem resolved_of_exhaustion {b : Stages R (singular R)} {ι : Type*}
    (K : ι → Set R.space)
    (hc : ∀ L : Set R.space, IsCompact L → ∃ i, L ⊆ K i)
    (h : ∀ i, b.DoneOn (K i)) : Parallel.Resolved R :=
  resolved_iff_exhausts.mpr ⟨b,Stages.exhausts_of_cofinal K hc h⟩


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
