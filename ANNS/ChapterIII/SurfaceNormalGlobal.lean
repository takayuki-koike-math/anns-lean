module

public import ANNS.ChapterIII.SurfaceNormalCompact

/-! # ANNS III.2.71–72. Log resolution on the whole space with finite marked locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
variable {K : Set R.space}

/-- The first sequence separates the branches of the support. The second
one makes the ideal invertible while preserving the separated branches. -/
theorem resolve_prepared (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hd : Dense I.supportᶜ) (hc : IsCompact (bad I))
    (hm : ∀ z ∈ bad I, ModeledAt R z 2)
    (hf : (remaining R I.support).Finite)
    (ha : ∀ z ∈ remaining R I.support, ModeledAt R z 2 ∧ PreparedAt R I.support z) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π := by
  obtain ⟨T,π,n,_,g,t,hs⟩ := separate h (analytic_support I hi) hd hf ha
  obtain ⟨S,ρ,_,_,_,c⟩ := finish h hi hd hc hm g t hs
  exact ⟨S,ρ ≫ π,c⟩

theorem resolve_inside (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (U : Opens R.space)
    (hf : ((U : Set R.space) ∩ (bad I ∪ remaining R I.support)).Finite)
    (ha : ∀ z ∈ (U : Set R.space) ∩ (bad I ∪ remaining R I.support),
      ModeledAt R z 2 ∧ PreparedAt R I.support z) :
    ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict I U) π := by
  let i := inclusion R U
  let J := Resolution.restrict I U
  have g := example_2_3_open h U
  have hc := restrict_coherent h hi U
  have hd := (restrict_nonzero h hi hn U).dense g hc.1
  have hb : bad J ⊆ i.val.base ⁻¹' ((U : Set R.space) ∩ (bad I ∪ remaining R I.support)) := by
    rw [show J = Resolution.restrict I U from rfl,bad_restrict]
    exact fun z hz => ⟨z.property,Or.inl hz⟩
  have hs : remaining (R.restrict U) J.support ⊆
      i.val.base ⁻¹' ((U : Set R.space) ∩ (bad I ∪ remaining R I.support)) := by
    have eq : J.support = i.val.base ⁻¹' I.support := restrict_support I U
    rw [eq]
    intro z hz
    exact ⟨z.property,Or.inr (remaining_pull (i := i) (example_2_31_i h)
      (example_2_31_i g) (analytic_support I hi.1) hz)⟩
  have hf' := hf.preimage (embedding i).injective.injOn
  refine resolve_prepared g hc.1 hd (hf'.subset hb).isCompact
    (fun z hz => ModeledAt.of_open i (ha _ (hb hz)).1) (hf'.subset hs) ?_
  intro z hz
  obtain ⟨a,b⟩ := ha _ (hs hz)
  exact ⟨ModeledAt.of_open i a,by rw [restrict_support]; exact prepared_pull (i := i) b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
