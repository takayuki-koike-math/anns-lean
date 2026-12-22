module

public import ANNS.ChapterIII.SurfaceLogAlong

/-! # ANNS III.2.71–72. An open neighbourhood downstairs with no remaining crossings -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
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
open Curve
attribute [local instance] Square.immersion
variable {K : Set R.space} {U V : Opens R.space}

theorem log_along_near (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K)
    (hd : ∀ z ∈ K ∩ I.support, ModeledAt R z 2) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (n : ℕ),
      LogAlong (Resolution.restrict I U) ((inclusion R U).val.base ⁻¹' K) π n := by
  obtain ⟨_,U,hu,_,T,π,m,a⟩ := principalize_near h hi hn hc
    (fun z hz => hd z ⟨hz.1,bad_support I hz.2⟩)
  have hk := compact_preimage_open (inclusion R U)
    (by rwa [OpenLift.incl_range] : K ⊆ range (inclusion R U).val.base) hc
  have g := example_2_3_open h U
  have co := restrict_coherent h hi U
  have ht : ∀ z ∈ (inclusion R U).val.base ⁻¹' K ∩ (Resolution.restrict I U).support,
      ModeledAt (R.restrict U) z 2 := by
    rw [restrict_support]
    exact fun z hz => ModeledAt.of_open (inclusion R U) (hd _ ⟨hz.1,hz.2⟩)
  obtain ⟨S,ρ,k,b⟩ := log_along g co.1 ((restrict_nonzero h hi hn U).dense g co.1) hk ht a
  exact ⟨U,hu,S,ρ ≫ π,m+k,b⟩

theorem LogAlong.near (a : LogAlong I K π n) :
    ∃ V : Opens R.space, K ⊆ V ∧ ∀ y ∈ π.val.base ⁻¹' (V : Set R.space),
      y ∈ π.val.base ⁻¹' I.support → SimpleAt T (π.val.base ⁻¹' I.support) y := by
  let D := remaining T (π.val.base ⁻¹' I.support)
  have hw := analytic_preimage a.proper.analytic π
  refine ⟨⟨(π.val.base '' closure D)ᶜ,
    (a.proper.proper.isClosedMap _ isClosed_closure).isOpen_compl⟩,?_,?_⟩
  · intro x hx
    rintro ⟨y,hy,rfl⟩
    have w : y ∈ π.val.base ⁻¹' I.support :=
      closure_minimal (fun _ hz => hz.1 : D ⊆ _) (analytic_closed hw) hy
    obtain ⟨d,s⟩ := a.good y ⟨hx,w⟩
    have e := prepared_near a.smooth hw (a.smooth.chart.dimension_iff.mpr d) (Or.inr s.1)
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hy _ e
    exact hz'.2 ((hz hz').symm ▸ s)
  intro y hy w
  by_contra hn
  exact hy ⟨y,subset_closure (show y ∈ D from ⟨w,hn⟩),rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
