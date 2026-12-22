module

public import ANNS.ChapterIII.HolomorphicImmersion
public import ANNS.ChapterIII.AtlasDimension
public import ANNS.ChapterIII.BiholomorphicGerm

/-! # III.2.178. Proper embeddings of equal dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

open Function Topology

variable {a : Chart X} {b : Chart Y}

theorem ImmersionAt.map_nhds (hi : A.ImmersionAt B F x)
    (hd : A.dim x = B.dim (F x)) : Filter.map F (𝓝 x) = 𝓝 (F x) := by
  let c := A.chart x
  let d := B.chart (F x)
  let J := (c.deriv d F x).toLinearMap
  have h : Module.finrank ℂ (H c.dim) = Module.finrank ℂ (H d.dim) := by
    simp only [H,Module.finrank_pi,Fintype.card_fin]
    exact hd
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=J) h).mp hi.2
  have hm := hi.1.2.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)
  rw [Chart.coord_at (A.mem x),Chart.coord,← Filter.map_map,← Filter.map_map,
    c.e.symm_map_nhds_eq (A.mem x)] at hm
  have he : d.e.symm ∘ d.e ∘ F =ᶠ[𝓝 x] F :=
    hi.1.1.eventually (d.e.eventually_left_inverse (B.mem _))
  rw [← Filter.map_congr he,← Filter.map_map,← Filter.map_map,hm,d.e.symm_map_nhds_eq (B.mem _)]

theorem Immersion.open_of_dim (hi : A.Immersion B F) (hd : ∀ z, A.dim z = B.dim (F z)) :
    IsOpenMap F := by
  apply isOpenMap_iff_nhds_le.mpr
  intro y
  exact (hi y).map_nhds (hd y) |>.ge

theorem ProperEmbedding.surjective_of_dim [Nonempty X] [PreconnectedSpace Y]
    (he : A.ProperEmbedding B F) (hd : ∀ z, A.dim z = B.dim (F z)) : Surjective F := by
  have h : IsClopen (Set.range F) :=
    ⟨he.proper.isClosedMap.isClosed_range,(he.immersion.open_of_dim hd).isOpen_range⟩
  exact Set.range_eq_univ.mp (h.eq_univ (Set.range_nonempty _))

theorem Immersion.regular_symm {e : X ≃ Y} (hi : A.Immersion B e)
    (hd : ∀ z, A.dim z = B.dim (e z)) : B.Regular A e.symm := by
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  obtain ⟨G,hg,he⟩ := (hi z).retraction
  apply hg.congr
  rw [← (hi z).map_nhds (hd z)]
  apply Filter.eventually_map.mpr
  filter_upwards [he] with w hw
  exact hw.trans (e.symm_apply_apply w).symm

def ProperEmbedding.biholo_of_dim [Nonempty X] [PreconnectedSpace Y]
    (he : A.ProperEmbedding B F) (hd : ∀ z, A.dim z = B.dim (F z)) : A.Biholo B :=
  let e := Equiv.ofBijective F ⟨he.embedding.injective,he.surjective_of_dim hd⟩
  ⟨e,he.immersion.regular,Immersion.regular_symm (e:=e) he.immersion hd⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
