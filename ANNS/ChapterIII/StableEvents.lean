module

public import ANNS.ChapterIII.StableExpansion
public import ANNS.ChapterIII.StablePersist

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

namespace Schedule

open Position

variable (C : CompactExhaustion R.space)
  {u : ℕ → Position R} {k : ℕ → ℕ}

/-- Edges chosen by the concatenation lemma carry centres with a
common support constraint at every subsequent checkpoint. -/
def sequenceStages (ha : AnalyticSubset R W) (hd : Dense Wᶜ)
    (a : Over (u 0).proj ∅) (e : ∀ j, Edge C W (k j) (u j) (u (j+1))) :
    Stages R W where
  analytic := ha
  dense := hd
  level j := (u j).obj
  initial j := (u j).proj
  edge j := (e j).choose
  start := a
  next j := (e j).choose_spec.1
  stage j := by
    rcases (e j).choose_spec.2 with h | ⟨Z,h,hz⟩
    · exact Or.inl h
    exact Or.inr ⟨Z,h,hz.trans (preimage_mono sdiff_subset)⟩

variable (ha : AnalyticSubset R W) (hd : Dense Wᶜ)
    (a : Over (u 0).proj ∅) (e : ∀ j, Edge C W (k j) (u j) (u (j+1)))
    (t : Monotone k)
    (v : ∀ n, ∃ j ≥ n, k j = n ∧ Checkpoint C W n (u j))

include t v in
theorem sequence_escapes : (sequenceStages C ha hd a e).Escapes := by
  intro K hk
  obtain ⟨n,hn⟩ := C.exists_superset_of_isCompact hk
  obtain ⟨j,_,hj,_⟩ := v (n+1)
  filter_upwards [eventually_ge_atTop j] with l hl
  have h : n + 1 ≤ k l := hj ▸ t hl
  have sub : K ⊆ radius (R := R) C (k l) :=
    hn.trans (radius_mono C h)
  rcases (e l).choose_spec.2 with g | ⟨Z,g,hz⟩
  · exact ⟨_,empty_subset _,g⟩
  exact ⟨Z,fun x hx => ⟨(hz hx).1,fun hp => (hz hx).2 (sub hp)⟩,g.over⟩

include v in
theorem sequence_finishes (s : SmoothOff R W) :
    (sequenceStages C ha hd a e).Finishes := by
  intro U hu
  obtain ⟨n,hn⟩ := C.exists_superset_of_isCompact hu
  apply frequently_atTop.2
  intro i
  obtain ⟨j,hj,_,_,h⟩ := v (max n i + 1)
  refine ⟨j,by omega,?_⟩
  rcases h with h | ⟨V,hv,q⟩
  · omega
  let b := sequenceStages C ha hd a e
  have good : b.Good V j := q
  exact good.restrict s fun x hx =>
    hv (C.subset (le_max_left n i) (hn (subset_closure hx.1)))

end Schedule

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
