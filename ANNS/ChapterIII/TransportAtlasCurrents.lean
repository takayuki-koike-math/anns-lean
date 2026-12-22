module

public import ANNS.ChapterIII.PullbackInCharts

/-! # ANNS III.2.100. Compatibility across all coordinate changes via the original pullCurrent -/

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
namespace Atlas.Potential

open Plurisubharmonic
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

variable {e e' : OpenPartialHomeomorph X (H n)}

theorem change (ha : A.Admits ⟨n,e⟩) (hb : A.Admits ⟨n,e'⟩)
    (hs : (U : Set X) ⊆ e.source) (ht : (U : Set X) ⊆ e'.source) :
    Biholomorphic (e' ∘ e.symm) (e ∘ e'.symm) (region ⟨n,e⟩ U) (region ⟨n,e'⟩ U) := by
  refine ⟨(region ⟨n,e⟩ U).isOpen,(region ⟨n,e'⟩ U).isOpen,
    regular_coords A.identity ha hb ht,regular_coords A.identity hb ha hs,
    maps_coords (F := id) (c := ⟨n,e'⟩) (U := U) ⟨n,e⟩ ht (mapsTo_id _),
    maps_coords (F := id) (c := ⟨n,e⟩) (U := U) ⟨n,e'⟩ hs (mapsTo_id _),?_,?_⟩
  · intro z hz
    simp only [Function.comp_apply,e'.left_inv (ht hz.2),e.right_inv hz.1]
  intro z hz
  simp only [Function.comp_apply,e.left_inv (hs hz.2),e'.right_inv hz.1]

theorem change_current (hu : Valid A U u) (hv : Valid A U v)
    (ha : A.Admits ⟨n,e⟩) (hb : A.Admits ⟨n,e'⟩)
    (hs : (U : Set X) ⊆ e.source) (ht : (U : Set X) ⊆ e'.source)
    (he : ∀ z ∈ U,SameAt A z u v) :
    localCurrent ⟨n,e⟩ U u =
      Bidegree.pullCurrent (change ha hb hs ht) (localCurrent ⟨n,e'⟩ U v) := by
  rw [equal_chart hu hv ha he]
  apply (PotentialCurrent.biholomorphic_iff (change ha hb hs ht) ⟨hv.local hb,rfl⟩).mp
  exact pull_coords hv hv A.identity ha hb ht (mapsTo_id _)

end Atlas.Potential
end ANNS.ChapterIII.ComplexGeometry
