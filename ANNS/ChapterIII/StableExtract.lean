module

public import ANNS.ChapterIII.StableResolve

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

namespace Extract

variable {f : T ⟶ R} (t : Tower f W) (ha : AnalyticSubset R W) (hd : Dense Wᶜ)

/-- Forget the final space and the projections from it. -/
def stages : Stages R W where
  level := t.level
  initial := t.initial
  edge := t.edge
  start := t.start
  stage := t.stage
  next := t.next
  analytic := ha
  dense := hd

theorem section_open {B : Set R.space} (a : Over f B)
    (u : L ⟶ R) [LocallyRingedSpace.IsOpenImmersion u.val]
    (h : ∀ x : L.space, u.val.base x ∉ B) :
    ∃ v : L ⟶ T, LocallyRingedSpace.IsOpenImmersion v.val ∧ v ≫ f = u := by
  have := a.open_comp
  obtain ⟨w,ho,e⟩ := sub_open u (incl f a.analytic ≫ f)
    (by rw [a.range]; exact range_subset_iff.mpr h)
  exact ⟨w ≫ incl f a.analytic,comp_open _ _,by rw [Category.assoc,e]⟩

theorem stabilizes : (stages t ha hd).Stabilizes := by
  intro K hk
  filter_upwards [t.finite K hk] with n hn
  obtain ⟨B,sub,m,a⟩ := hn
  refine ⟨B,sub,a,?_⟩
  intro k
  let i := inclusion (t.level n) (outside a.analytic)
  obtain ⟨v,_,e⟩ := section_open m i fun p => p.property
  refine ⟨v ≫ t.tail k,?_⟩
  change (v ≫ t.tail k) ≫ t.initial k = i ≫ t.initial n
  rw [Category.assoc,← t.factor k,← e,Category.assoc,← t.factor n]

theorem finishes (h : Crossings.Simple T (f.val.base ⁻¹' W)) :
    (stages t ha hd).Finishes := by
  intro V hc
  apply Filter.Eventually.frequently
  filter_upwards [t.finite _ hc] with n hn
  obtain ⟨B,sub,m,_⟩ := hn
  let i := inclusion (t.level n) (preOpen (t.initial n) V)
  obtain ⟨v,ho,e⟩ := section_open m i fun p hp => (sub hp).2 (subset_closure p.property)
  have eq : v ≫ f = i ≫ t.initial n := by
    rw [← e,Category.assoc,← t.factor n]
  change Crossings.Simple _ ((i ≫ t.initial n).val.base ⁻¹' W)
  rw [← eq]
  exact OpenRestriction.simple v h

end Extract

/-- Equivalent formulation of the full conclusion of III.2.72 in
terms of finite stages, without a proposed limit in the hypotheses. -/
theorem resolved_iff_stages :
    Parallel.Resolved R ↔ ∃ b : Stages R (singular R), b.Stabilizes ∧ b.Finishes := by
  constructor
  · rintro ⟨T,f,_,m,_,a,t,_⟩
    exact ⟨Extract.stages t m.analytic m.downstairs,Extract.stabilizes t _ _,
      Extract.finishes t _ _ a⟩
  rintro ⟨b,s,h⟩
  exact resolved_of_stages s h


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
