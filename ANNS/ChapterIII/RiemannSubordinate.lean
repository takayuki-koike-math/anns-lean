module

public import ANNS.ChapterIII.OpenCurvePanels
public import Mathlib.Topology.Metrizable.Urysohn

/-! # Triangulation of second-countable Riemann surfaces

Every face lies in some prescribed neighborhood. We can therefore make
the faces near distinct points of a closed discrete set disjoint.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


open OpenCurve Simultaneous TopologicalSpace
open scoped Manifold ContDiff

theorem riemann_subordinate [T2Space X] [SecondCountableTopology X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ∞ X] {V : X → Set X} (hv : ∀ x, V x ∈ 𝓝 x) :
    ∃ ι : Type, ∃ T : Triangulation X ι, Subordinate T V := by
  let := ChartedSpace.locallyCompactSpace ℂ X
  obtain ⟨C⟩ := small_cover hv
  obtain ⟨D⟩ := make_family C
  obtain ⟨U,hU⟩ := D.tiling
  exact hU.triangulate

/-- No compactness, connectedness, classification or triangulation input. -/
theorem riemann_triangulable (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X] :
    Triangulable X := by
  obtain ⟨ι,T,_⟩ := riemann_subordinate (V := fun _ : X => univ) (fun _ => Filter.univ_mem)
  exact ⟨ι,⟨T⟩⟩

def Sparse (S : Set X) : Prop := ∀ K, IsCompact K → (S ∩ K).Finite

theorem sparse_of_closed_discrete {S : Set X} (hc : IsClosed S) (hd : IsDiscrete S) :
    Sparse S := fun _ hk => (hk.inter_left hc).finite (hd.mono inter_subset_left)

theorem Sparse.union {S Z : Set X} (hs : Sparse S) (hz : Sparse Z) : Sparse (S ∪ Z) :=
  fun K hk => by rw [union_inter_distrib_right]; exact (hs K hk).union (hz K hk)

theorem sparse_iUnion {J : Type} [Finite J] {S : J → Set X} (hs : ∀ j, Sparse (S j)) :
    Sparse (⋃ j, S j) := by
  intro K hk
  rw [iUnion_inter]
  exact finite_iUnion fun j => hs j K hk

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem Sparse.separation {S : Set X} (hs : Sparse S) :
    ∃ V : X → Set X, (∀ x, V x ∈ 𝓝 x) ∧
      ∀ u v, ∀ x ∈ S, ∀ y ∈ S, x ∈ V u → y ∈ V v → (V u ∩ V v).Nonempty → x = y := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let V := fun x : X => {y | ∀ z ∈ S, z ≠ x → dist y x < dist y z}
  have hv (x : X) : V x ∈ 𝓝 x := by
    obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
    have h' : K \ ((S ∩ K) \ {x}) ∈ 𝓝 x :=
      Filter.inter_mem hx ((hs _ hK).sdiff.isClosed.isOpen_compl.mem_nhds
        (fun h => h.2 rfl))
    obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h'
    refine Metric.mem_nhds_iff.mpr ⟨r/2,half_pos hr,?_⟩
    intro y hy z hz hn
    have hzx : r ≤ dist z x := by
      by_contra! h
      have hm := he (Metric.mem_ball.mpr h)
      exact hm.2 ⟨⟨hz,hm.1⟩,hn⟩
    have hd := dist_triangle z y x
    rw [dist_comm z y] at hd
    have hh := Metric.mem_ball.mp hy
    linarith
  have one (x : X) (hx : x ∈ S) (u : X) (hu : x ∈ V u) : x = u := by
    by_contra hn
    exact (not_lt_of_ge dist_nonneg) ((hu x hx hn).trans_eq (dist_self _))
  refine ⟨V,hv,?_⟩
  rintro u v x hx y hy hu hv ⟨z,hz,hz'⟩
  have he := one x hx u hu
  have he' := one y hy v hv
  subst u v
  by_contra hn
  exact (hz _ hy (Ne.symm hn)).asymm (hz' _ hx hn)

end ANNS.ChapterIII.Triangulations
