module

public import ANNS.ChapterIII.SurfaceNormalNearby

/-! # ANNS III.2.71–72. An open neighbourhood retaining only finitely many marked points -/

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

theorem finite_marks {X : Type} [TopologicalSpace X] {K F : Set X}
    (hc : IsCompact K) (ha : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ F → y = x) :
    ∃ U : Opens X, K ⊆ U ∧ ((U : Set X) ∩ F).Finite ∧ (U : Set X) ∩ F ⊆ K := by
  let D (x : X) := interior {y | y ∈ F → y = x}
  obtain ⟨t,ht,hk⟩ := hc.elim_nhds_subcover D (fun x hx =>
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (ha x hx)))
  let U : Opens X := ⟨⋃ z ∈ t, D z,isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior⟩
  have he : (U : Set X) ∩ F ⊆ (t : Set X) := by
    intro y hy
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp hy.1
    have e : y = z := interior_subset (s := {w | w ∈ F → w = z}) h hy.2
    exact e.symm ▸ hz
  exact ⟨U,hk,t.finite_toSet.subset he,he.trans ht⟩

theorem marks (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hc : IsCompact K) (ha : ∀ z ∈ K ∩ I.support, ModeledAt R z 2 ∧ PreparedAt R I.support z) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ((U : Set R.space) ∩ (bad I ∪ remaining R I.support)).Finite ∧
      (U : Set R.space) ∩ (bad I ∪ remaining R I.support) ⊆ K := by
  apply finite_marks hc
  intro z hz
  by_cases h' : z ∈ I.support
  · obtain ⟨hd,hp⟩ := ha z ⟨hz,h'⟩
    obtain ⟨n,b⟩ := surface_bound h hd (I.atPoint z)
    filter_upwards [Bound.near (example_2_31_i h) (I.finite_iff.mp hi z) b,
      prepared_near h (analytic_support I hi) (h.chart.dimension_iff.mpr hd) hp]
      with y hb hr
    exact fun he => he.elim hb hr
  filter_upwards [I.closed.isOpen_compl.eventually_mem h'] with _ hy
  exact fun he => (hy (he.elim (fun hb => bad_support I hb) (fun hr => hr.1))).elim

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
