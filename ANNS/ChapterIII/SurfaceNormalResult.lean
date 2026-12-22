module

public import ANNS.ChapterIII.SurfaceNormalGlobal

/-! # ANNS III.2.71–72. Log resolution of all point ideals and ordinary crossings on surfaces -/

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

theorem prepared_neighbourhood (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K)
    (ha : ∀ z ∈ K ∩ I.support, ModeledAt R z 2 ∧ PreparedAt R I.support z) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict I U) π := by
  obtain ⟨U,hu,hf,hk⟩ := marks h hi.1 hc ha
  refine ⟨U,hu,resolve_inside h hi hn U hf ?_⟩
  intro z hz
  exact ha z ⟨hk hz,hz.2.elim (fun e => bad_support I e) (fun e => e.1)⟩

/-- Formula (168), including simple normal crossings, for arbitrary
multiplicities and embedded points on an ordinary crossing support. -/
theorem prepared_2_71 (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K)
    (ha : ∀ z ∈ K ∩ I.support, ModeledAt R z 2 ∧ PreparedAt R I.support z) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          HasSNC (toWeil a.smooth D) := by
  obtain ⟨U,hu,T,π,a⟩ := prepared_neighbourhood h hi hn hc ha
  exact ⟨U,hu,T,π,a,a.formula_168⟩

theorem isolated_2_71 (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K)
    (hd : ∀ z ∈ K ∩ I.support, ModeledAt R z 2) (a : IsolatedAlong I.support K) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (b : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          HasSNC (toWeil b.smooth D) := by
  apply prepared_2_71 h hi hn hc
  intro z hz
  obtain ⟨V,hv,he⟩ := a z hz
  refine ⟨hd z hz,Or.inl ?_⟩
  filter_upwards [hv.eventually_mem (he.ge (mem_singleton _)).1] with y hy
  exact fun e => he.le ⟨hy,e⟩

theorem compact_prepared (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact I.support)
    (ha : ∀ z ∈ I.support, ModeledAt R z 2 ∧ PreparedAt R I.support z) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π := by
  obtain ⟨U,hu,hf,_⟩ := marks h hi.1 hc (fun z hz => ha z hz.1)
  have hc' := hc.of_isClosed_subset (bad_closed hi.1) (bad_support I)
  exact resolve_prepared h hi.1 (hn.dense h hi.1) hc'
    (fun z hz => (ha z (bad_support I hz)).1)
    (hf.subset (fun _ hz => ⟨hu hz.1,Or.inr hz⟩)) (fun z hz => ha z hz.1)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
