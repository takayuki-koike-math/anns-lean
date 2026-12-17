module

public import ANNS.ChapterIII.BundleTransition

/-! # ANNS III.2.11. Total complex manifold of a vector bundle -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {κ : Type} {π₀ : Z → X} {C : Atlas Z}
    {D : CousinData.Atlas κ X Z (ComplexGL r) (H r) π₀}

namespace Transitions

variable (h : Transitions A D)

include h in
theorem compatible : BundleAtlas.Holomorphic A (plain r) D.trivialization :=
  BundleAtlas.of_action _ _ _ (formula_142.mp h)

def total (h : Transitions A D) : Atlas Z :=
  BundleAtlas.atlas A (plain r) D.trivialization D.cover h.compatible

theorem charts : Holomorphic A h.total D :=
  fun i ↦ ⟨fun _ hz ↦ BundleAtlas.trivialization _ _ _ D.cover h.compatible i hz,
    fun _ hz ↦ BundleAtlas.trivialization_inv _ _ _ D.cover h.compatible i hz⟩

theorem manifold [T2Space X] [SecondCountableTopology X] :
    IsComplexManifold h.total.object :=
  BundleAtlas.manifold _ _ _ D.cover h.compatible

theorem pure (ha : A.Pure n) : h.total.Pure (n+r) :=
  BundleAtlas.pure _ _ _ D.cover h.compatible ha (plain_pure _)

end Transitions

theorem Holomorphic.projection (h : Holomorphic A C D) : C.Regular A π₀ := by
  intro z
  obtain ⟨i,hi⟩ := D.cover (π₀ z)
  let a := D.trivialization i
  have hz : z ∈ a.source := a.mem_source.mpr hi
  apply ((Atlas.fst A (plain r) _).comp ((h i).forward z hz)).congr
  exact (a.open_source.eventually_mem hz).mono fun y hy ↦ a.proj_toFun y hy

theorem Holomorphic.identity {C' : Atlas Z} (h : Holomorphic A C D)
    (h' : Holomorphic A C' D) : C.Regular C' id := by
  intro z
  obtain ⟨i,hi⟩ := D.cover (π₀ z)
  let a := D.trivialization i
  have hz : z ∈ a.source := a.mem_source.mpr hi
  apply (((h' i).inverse _ (a.map_source hz)).comp ((h i).forward z hz)).congr
  exact (a.open_source.eventually_mem hz).mono fun _ hy ↦ a.toOpenPartialHomeomorph.left_inv hy

theorem Holomorphic.unique {C' : Atlas Z} (h : Holomorphic A C D)
    (h' : Holomorphic A C' D) : C.Equivalent C' :=
  ⟨h.identity h',h'.identity h⟩

theorem definition_2_11 [T2Space X] [SecondCountableTopology X] :
    Transitions A D ↔ ∃ C : Atlas Z, IsComplexManifold C.object ∧ C.Regular A π₀ ∧
      Holomorphic A C D ∧ ∀ C' : Atlas Z, Holomorphic A C' D → C.Equivalent C' :=
  ⟨fun h ↦ ⟨h.total,h.manifold,h.charts.projection,h.charts,fun _ ↦ h.charts.unique⟩,
    fun ⟨_,_,_,h,_⟩ ↦ h.transitions⟩

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
