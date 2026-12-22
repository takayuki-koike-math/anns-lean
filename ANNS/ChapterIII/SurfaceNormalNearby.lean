module

public import ANNS.ChapterIII.SurfaceNormalFinish

/-! # ANNS III.2.71–72. Away from the centre an ordinary plane crossing has just one branch -/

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
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p q : X} {B : Set X}

theorem single_zero {v : H 2} (hv : v ≠ 0) {i j : Fin 2}
    (hi : v i = 0) (hj : v j = 0) : i = j := by
  by_contra h
  apply hv
  funext k
  have he : k = i ∨ k = j := by omega
  rcases he with rfl|rfl
  · exact hi
  · exact hj

theorem nearby_axis (c : Center M p 1) (hq : q ∈ c.e.source) (hne : q ≠ p)
    {s : Finset (Fin 2)} (a : ∀ᶠ w in 𝓝 q, w ∈ B ↔ ∃ j ∈ s, c.e w j = 0)
    (hb : q ∈ B) :
    ∃ (d : Center M q 1) (i : Fin 2), ∀ᶠ w in 𝓝 q, w ∈ B ↔ d.e w i = 0 := by
  have hn : c.e q ≠ 0 := mt (c.eq_iff hq).mp hne
  obtain ⟨i,hi,h₀⟩ := a.self_of_nhds.mp hb
  have he (k : Fin 2) : ∀ᶠ w in 𝓝 q, c.e w k = 0 → k = i := by
    by_cases h : k = i
    · exact Eventually.of_forall (fun _ _ => h)
    have ht : ContinuousAt (fun w => c.e w k) q :=
      (continuous_apply k).continuousAt.comp (c.e.continuousAt hq)
    filter_upwards [ht.eventually_ne (show c.e q k ≠ 0 from
      fun hk => h (single_zero hn hk h₀))] with _ hw hk
    exact (hw hk).elim
  let d : Center M q 1 :=
    ⟨c.e.trans (Atlas.translate (c.e q)),Atlas.admits_shift c.admitted _,
      ⟨hq,mem_univ _⟩,sub_self _⟩
  refine ⟨d,i,?_⟩
  filter_upwards [a,eventually_all.mpr he] with w hw hk
  change w ∈ B ↔ c.e w i - c.e q i = 0
  rw [h₀,sub_zero,hw]
  refine ⟨?_,fun h => ⟨i,hi,h⟩⟩
  rintro ⟨j,_,h⟩
  exact (hk j h) ▸ h

theorem prepared_near (h : IsComplexManifold R) (hw : AnalyticSubset R W)
    (hp : h.chart.dimension x = 1+1) (a : PreparedAt R W x) :
    ∀ᶠ y in 𝓝 x, y ∈ remaining R W → y = x := by
  rcases a with ha|ha
  · exact (show ∀ᶠ z in 𝓝 x, z ∈ W → z = x from ha).mono (fun _ b hc => b hc.1)
  obtain ⟨c,s,_,he⟩ := adapted_center h hp ha
  have k : IsComplexSpace h.chart.atlas.object := by
    let := h.hausdorff
    let := h.countable
    exact example_2_31_i h.chart.atlas.manifold
  have hb : AnalyticSubset h.chart.atlas.object W :=
    analytic_preimage hw h.chart.identification.hom
  have := iso_open h.chart.identification.symm
  filter_upwards [c.e.open_source.eventually_mem c.mem,he.eventually_nhds] with z hz he'
  intro hr
  by_contra hn
  obtain ⟨d,i,hd⟩ := nearby_axis c hz hn he' hr.1
  exact hr.2 (SimpleAt.open_pull (y := z) h.chart.identification.symm.hom
    k (example_2_31_i h) hb (of_one_axis k hb d i hd))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
