module

public import ANNS.ChapterIII.CurveChangeIsolated
public import ANNS.ChapterIII.AnalyticTriangulation
public import ANNS.Riemann.Triangulation

/-! # Compact complex curves, disk charts and finite analytic frontiers

We allow disconnected curves and analytic subsets containing whole components.
Only the frontier, rather than the full subset, must be discrete.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Function Filter
open scoped Topology Classical Manifold ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open SimplicialStars Triangulations

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}
    {X : Type} [TopologicalSpace X]

namespace SmoothTriangulation

open Intersection.CurveChange
variable {M : Atlas X} (a : M.Pure 1)

def coord (x : X) := (a.coord x).transHomeomorph coordOne.toHomeomorph

@[instance_reducible] def charted : ChartedSpace ℂ X where
  atlas := range (coord a)
  chartAt := coord a
  mem_chart_source := a.mem
  chart_mem_atlas x := ⟨x,rfl⟩

theorem manifold :
    letI := charted a
    IsManifold 𝓘(ℂ) ∞ X := by
  let := charted a
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ z hz
  have ha := (Atlas.Pure.transition (a.admitted p) (a.admitted q)).forward
    (coordOne.symm z) ⟨hz.1.1,hz.1.2⟩
  exact ((coordOne.contDiff.contDiffAt.comp _ ha.contDiffAt).comp z
    coordOne.symm.contDiff.contDiffAt).contDiffWithinAt

include a in
theorem triangulate [T2Space X] [CompactSpace X] : Triangulable X := by
  let := charted a
  let := manifold a
  exact ANNS.Riemann.compact_riemann_triangulable X

include a in
theorem discrete_frontier {S : Set X} (hs : M.AnalyticSubset S) (hc : IsClosed S) :
    IsDiscrete (frontier S) := by
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  obtain ⟨U,hu,m,s,he⟩ := Atlas.definition_2_27.mp hs x
  have hn : ∃ i, ¬ ∀ᶠ y in 𝓝 x, Atlas.extend (s i) y = 0 := by
    by_contra hh
    push Not at hh
    apply hx.2
    rw [mem_interior_iff_mem_nhds]
    have hall : ∀ᶠ y in 𝓝 x, ∀ i, Atlas.extend (s i) y = 0 := eventually_all.mpr hh
    filter_upwards [U.isOpen.mem_nhds hu,hall] with y hy h
    exact (he ⟨y,hy⟩).mpr fun i => (Atlas.extend_eq (s i) ⟨y,hy⟩).symm.trans (h i)
  obtain ⟨i,hi⟩ := hn
  have hne := (isolated_zero a x (Atlas.extend_good (s i) hu)).resolve_left hi
  rw [inf_principal_eq_bot]
  filter_upwards [hne,mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hu)] with y hy hy'
  intro h
  exact hy ((Atlas.extend_eq (s i) ⟨y,hy'⟩).trans ((he ⟨y,hy'⟩).mp (hc.frontier_subset h) i))

theorem finite_frontier [CompactSpace R.space] (h : IsComplexManifold R)
    (b : h.chart.atlas.Pure 1) (ha : AnalyticSubset R A) : (frontier A).Finite :=
  isClosed_frontier.isCompact.finite
    (discrete_frontier b (Integration.analytic_atlas h ha) (analytic_closed ha))

end SmoothTriangulation
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
