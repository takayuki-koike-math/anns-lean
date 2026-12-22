module

public import ANNS.ChapterIII.SurfaceBranchTotal

/-! # ANNS III.2.71–72. Extracting a centred atlas chart from a normal crossing patch -/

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

theorem adapted_center (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1)
    (ha : NormalAt R W x) :
    ∃ (c : Center h.chart.atlas x n) (s : Finset (Fin (n+1))), s.Nonempty ∧
      ∀ᶠ z in 𝓝 x, z ∈ W ↔ ∃ j ∈ s, c.e z j = 0 := by
  obtain ⟨a,s,hs,he⟩ := ha
  have hd := (a.modeledAt a.center_mem).unique (h.chart.dimension_iff.mp hp)
  obtain ⟨m,V,j,hj,p,ep⟩ := a
  change m = n + 1 at hd
  subst m
  let a : ANNS.ChapterIII.ComplexGeometry.Patch R x := ⟨n+1,V,j,hj,p,ep⟩
  let c : Center h.chart.atlas x n :=
    ⟨a.toChart.e.trans (Atlas.translate (a.toChart.e x)),
      Atlas.admits_shift (induced_admits h.chart.patches a) _,⟨a.center_mem,mem_univ _⟩,sub_self _⟩
  refine ⟨c,s,hs,?_⟩
  have hh : Filter.map j.val.base (𝓝 (show (model V).space from p)) = 𝓝 x :=
    (hj.base_open.map_nhds_eq p).trans (congrArg nhds ep)
  rw [← hh,eventually_map]
  change ∀ᶠ q in 𝓝 p, j.val.base q ∈ W ↔
    ∃ k ∈ s, a.toChart.e (j.val.base q) k - a.toChart.e x k = 0
  have hc : a.toChart.e x = p.val :=
    (congrArg a.toChart.e ep).symm.trans (a.chart_i p)
  filter_upwards [he] with q hq
  have hq' : a.toChart.e (j.val.base q) = q.val := a.chart_i q
  simpa only [hq',hc,sub_eq_zero] using hq

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
