module

public import ANNS.ChapterIII.AtlasIsomorphisms
public import ANNS.ChapterIII.BiholomorphicDifferential

/-! # ANNS III.2.1. Biholomorphic changes of coordinates on their full overlap -/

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

variable {a : Chart X} {b : Chart Y}

/-- Coordinates on all of the overlap, with no shrinking built into the statement. -/
def overlap (a : Chart X) (b : Chart Y) (e : X ≃ₜ Y) :
    OpenPartialHomeomorph (H a.dim) (H b.dim) :=
  (a.e.symm.trans e.toOpenPartialHomeomorph).trans b.e

theorem overlap_source {e : X ≃ₜ Y} {z : H a.dim} :
    z ∈ (overlap a b e).source ↔ z ∈ a.e.target ∧ e (a.e.symm z) ∈ b.e.source :=
  ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,trivial⟩,h.2⟩⟩

theorem overlap_target {e : X ≃ₜ Y} {z : H b.dim} :
    z ∈ (overlap a b e).target ↔ z ∈ b.e.target ∧ e.symm (b.e.symm z) ∈ a.e.source :=
  ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,trivial,h.2⟩⟩

theorem overlap_mem {e : X ≃ₜ Y} (ha : x ∈ a.e.source) (hb : e x ∈ b.e.source) :
    a.e x ∈ (overlap a b e).source :=
  overlap_source.mpr ⟨a.e.map_source ha,by rw [a.e.left_inv ha]; exact hb⟩

theorem coord_analytic (ha : A.Admits a) (hb : B.Admits b)
    (hf : A.Regular B F) (z : H a.dim) (hz : z ∈ a.e.target)
    (hk : F (a.e.symm z) ∈ b.e.source) : AnalyticAt ℂ (Chart.coord a b F) z := by
  have h := ((coordinates ha hb (a.e.map_target hz) hk).mp (hf _)).2
  rwa [a.e.right_inv hz] at h

theorem change (ha : A.Admits a) (hb : B.Admits b) (e : X ≃ₜ Y)
    (h : A.Regular B e) (k : B.Regular A e.symm) :
    Biholomorphic (Chart.coord a b e) (Chart.coord b a e.symm)
      (overlap a b e).source (overlap a b e).target := by
  let c := overlap a b e
  refine ⟨c.open_source,c.open_target,?_,?_,c.mapsTo,c.symm.mapsTo,
    fun _ hx ↦ c.left_inv hx,fun _ hy ↦ c.right_inv hy⟩
  · intro z hz
    exact coord_analytic ha hb h z (overlap_source.mp hz).1 (overlap_source.mp hz).2
  · intro z hz
    exact coord_analytic hb ha k z (overlap_target.mp hz).1 (overlap_target.mp hz).2

theorem change_id {d : Chart X} (ha : A.Admits a) (hd : A.Admits d) :
    Biholomorphic (Chart.coord a d id) (Chart.coord d a id)
      (overlap a d (Homeomorph.refl X)).source (overlap a d (Homeomorph.refl X)).target :=
  change ha hd (Homeomorph.refl X) (identity A) (identity A)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
