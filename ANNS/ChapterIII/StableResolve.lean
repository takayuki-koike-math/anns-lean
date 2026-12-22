module

public import ANNS.ChapterIII.StableFinish
public import ANNS.ChapterIII.SimpleCompactWindows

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

namespace Stages.Stabilizes

open LimitGluing
attribute [local instance] enter_open
variable {b : Stages R W} (s : b.Stabilizes)


theorem simple_around (h : b.Finishes) (K : Set s.space.space) (hk : IsCompact K) :
    ∃ U : Opens s.space.space, K ⊆ (U : Set s.space.space) ∧
      Crossings.Simple (s.space.restrict U)
        ((inclusion s.space U).val.base ⁻¹' (s.mapTo.val.base ⁻¹' W)) := by
  let := b.start.target.hausdorff
  let := remark_2_30 b.start.target
  have hc : IsCompact (s.mapTo.val.base '' K : Set R.space) :=
    hk.image s.mapTo.val.base.hom.continuous
  obtain ⟨L,hL,hi,_⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  let V : Opens R.space := ⟨interior L,isOpen_interior⟩
  have hv : IsCompact (closure (V : Set R.space)) :=
    hL.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hL.isClosed)
  exact ⟨preOpen s.mapTo V,fun x hx => hi (mem_image_of_mem _ hx),s.window_simple h V hv⟩

/-- Simplicity on the entire limit. A single compact window detects
whether two local branches belong to the same global component. -/
theorem simple (h : b.Finishes) :
    Crossings.Simple s.space (s.mapTo.val.base ⁻¹' W) := by
  refine simple_of_compact_windows ?_ (s.simple_around h)
  apply (manifold_iff_nonSingular s.space_complex).mpr
  intro x
  obtain ⟨U,hu,hs⟩ := s.simple_around h {x} isCompact_singleton
  let y : (s.space.restrict U).space := ⟨x,hu rfl⟩
  obtain ⟨k,hm⟩ := hs.1.1.1.chart y
  exact ⟨k,(ModeledAt.open_iff (x := y) (inclusion s.space U)).mpr hm⟩

end Stages.Stabilizes

/-- A resolution of the form required in III.2.72 can be built from
the finite stages alone, with the stated control on every compact set. -/
theorem resolved_of_stages {b : Stages R (singular R)}
    (s : b.Stabilizes) (h : b.Finishes) : Parallel.Resolved R :=
  Parallel.Resolvable.complete ⟨s.space,s.mapTo,s.simple h,⟨s.tower⟩⟩
    b.start.target b.start.targetReduced


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
