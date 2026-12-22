module

public import ANNS.ChapterIII.StableEquivalence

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

/-- A simple transform over an open V remains simple after adjoining
the entire complement of the original exceptional set. -/
theorem extend_simple {f : T ⟶ R} (m : Over f W) (h : SmoothOff R W)
    (V : Opens R.space)
    (a : Crossings.Simple (T.restrict (preOpen f V))
      ((inclusion T (preOpen f V) ≫ f).val.base ⁻¹' W)) :
    Crossings.Simple (T.restrict (preOpen f (V ⊔ outside m.analytic)))
      ((inclusion T (preOpen f (V ⊔ outside m.analytic)) ≫ f).val.base ⁻¹' W) := by
  let U := V ⊔ outside m.analytic
  let i := inclusion T (preOpen f V)
  let j := inclusion T (preOpen f U)
  have sub : range i.val.base ⊆ range j.val.base := by
    rw [OpenLift.incl_range,OpenLift.incl_range]
    exact fun _ hx => Or.inl hx
  obtain ⟨u,hu,e⟩ := sub_open i j sub
  have hs : (j ≫ f).val.base ⁻¹' W ⊆ range u.val.base := by
    intro x hx
    have hv : f.val.base (j.val.base x) ∈ V :=
      Or.resolve_right x.property (fun hp => hp hx)
    obtain ⟨y,hy⟩ := (show j.val.base x ∈ range i.val.base from ⟨⟨_,hv⟩,rfl⟩)
    refine ⟨y,(embedding j).injective ?_⟩
    change (u ≫ j).val.base y = _
    rw [e,hy]
  have hr : SmoothOff (T.restrict (preOpen f U)) ((j ≫ f).val.base ⁻¹' W) := by
    intro x hx
    obtain ⟨k,hk⟩ := smooth_preimage m h (j.val.base x) hx
    exact ⟨k,(ModeledAt.open_iff j).mp hk⟩
  have hm := manifold_of_open u (space_out j m.source) hs hr a.1.1.1
  apply simple_in u hm (analytic_preimage m.analytic (j ≫ f)) hs
  change Crossings.Simple _ ((u ≫ j ≫ f).val.base ⁻¹' W)
  rw [← Category.assoc,e]
  exact a

theorem DoneOn.extend {K : Set R.space} (a : b.DoneOn (K ∩ W)) (h : SmoothOff R W) :
    b.DoneOn K := by
  obtain ⟨V,hv,n,B,hs,ha,c,t⟩ := a
  let m := b.initial_over n
  refine ⟨V ⊔ outside m.analytic,?_,n,B,?_,ha,c,extend_simple m h V t⟩
  · intro x hx
    by_cases hw : x ∈ W
    · exact Or.inl (hv ⟨hx,hw⟩)
    exact Or.inr hw
  intro x hx
  obtain ⟨hw,hv'⟩ := hs hx
  exact ⟨hw,fun e => Or.elim e hv' (fun hp => hp hw)⟩

theorem exhausts_of_singular {ι : Type*} (h : SmoothOff R W) (K : ι → Set R.space)
    (hc : ∀ L : Set R.space, L ⊆ W → IsCompact L → ∃ i, L ⊆ K i)
    (a : ∀ i, b.DoneOn (K i)) : b.Exhausts := by
  intro L hl
  obtain ⟨i,hi⟩ := hc (L ∩ W) inter_subset_right (hl.inter_right (analytic_closed b.analytic))
  exact ((a i).mono hi).extend h

end Stages

/-- No exhaustion of the ambient space is needed. It suffices to
exhaust the singular set, with a single stage witnessing each member. -/
theorem resolved_of_singular_exhaustion {b : Stages R (singular R)} {ι : Type*}
    (K : ι → Set R.space)
    (hc : ∀ L : Set R.space, L ⊆ singular R → IsCompact L → ∃ i, L ⊆ K i)
    (a : ∀ i, b.DoneOn (K i)) : Parallel.Resolved R :=
  resolved_iff_exhausts.mpr ⟨b,Stages.exhausts_of_singular (singular_smooth_off R) K hc a⟩


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
