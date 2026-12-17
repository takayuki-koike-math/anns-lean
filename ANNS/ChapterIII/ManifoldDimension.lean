module

public import ANNS.ChapterIII.AtlasDimension
public import ANNS.ChapterIII.StructureAtlasIso

/-! # ANNS III.2.1. The dimension specified by (138) and purity for a locally ringed space -/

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

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

theorem ModeledAt.unique (ha : ModeledAt R x n) (hb : ModeledAt R x m) : n = m := by
  obtain ⟨a,rfl⟩ := ha.patch
  obtain ⟨b,rfl⟩ := hb.patch
  let c := a.toChart.e.symm.trans b.toChart.e
  have h : Biholomorphic c c.symm c.source c.target := by
    refine ⟨c.open_source,c.open_target,?_,?_,c.mapsTo,c.symm.mapsTo,
      fun _ hx ↦ c.left_inv hx,fun _ hy ↦ c.right_inv hy⟩
    · intro z hz
      have ht := (a.transition b (a.toChart.e.map_target hz.1) hz.2).2
      rw [a.toChart.e.right_inv hz.1] at ht
      exact ht
    · intro z hz
      have ht := (b.transition a (b.toChart.e.map_target hz.1) hz.2).2
      rw [b.toChart.e.right_inv hz.1] at ht
      exact ht
  exact h.dimension ⟨a.toChart.e x,a.toChart.e.map_source a.center_mem,
    (congrArg (fun z ↦ z ∈ b.toChart.e.source) (a.toChart.e.left_inv a.center_mem)).mpr b.center_mem⟩

abbrev Modeled.atlas (h : Modeled R) := induced h.patches

def Modeled.dimension (h : Modeled R) (z : R.space) : ℕ := h.atlas.dim z

theorem Modeled.at_dimension (h : Modeled R) (z : R.space) :
    ModeledAt R z (h.dimension z) :=
  (h.patches z).modeledAt (h.patches z).center_mem

theorem Modeled.dimension_iff (h : Modeled R) :
    h.dimension x = n ↔ ModeledAt R x n :=
  ⟨fun e ↦ e ▸ h.at_dimension x,fun a ↦ (h.at_dimension x).unique a⟩

theorem Modeled.dimension_locallyConstant (h : Modeled R) :
    IsLocallyConstant h.dimension := h.atlas.dim_locallyConstant

theorem Modeled.dimension_component (h : Modeled R) (hy : y ∈ connectedComponent x) :
    h.dimension x = h.dimension y := h.atlas.dim_component hy

def PureDim (R : LocRingSpC) (n : ℕ) : Prop := ∀ x : R.space, ModeledAt R x n

theorem pure_iff (h : Modeled R) : PureDim R n ↔ h.atlas.Pure n :=
  forall_congr' fun _ ↦ h.dimension_iff.symm

theorem Atlas.pure_iff (A : Atlas X) : PureDim A.object n ↔ A.Pure n := by
  refine ⟨fun h x ↦ (A.modeledAt x).unique (h x),?_⟩
  intro h x
  have he : (A.chart x).dim = n := h x
  exact he ▸ A.modeledAt x

theorem model_pure (V : Opens (H n)) : PureDim (model V) n :=
  ((domain V).pure_iff).mpr (domain_pure V)

end ANNS.ChapterIII.ComplexGeometry
