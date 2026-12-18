module

public import ANNS.ChapterIII.CoprimeSections
public import ANNS.ChapterIII.RegularComponentsTest

/-! # ANNS III.2.64. Extension of a regular germ to a regular local equation -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

theorem nonzero_near (h : IsComplexManifold R) {s : Sections R.space U}
    (hx : x ∈ U) (hn : germAt R hx s ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, germAt R hy s ≠ 0 := by
  let p : U := ⟨x,hx⟩
  have hs := example_2_3_open h U
  have he : (onOpen R s).germ p ≠ 0 := by
    rw [stalkOn_eq,map_ne_zero_iff _ (stalkOn R p).injective]
    exact hn
  rw [← nhdsWithin_eq_nhds.mpr (U.isOpen.mem_nhds hx)]
  refine (eventually_nhds_subtype_iff (U : Set R.space) p (fun y ↦ ∀ hy : y ∈ U,
    germAt R hy s ≠ 0)).mp ?_
  filter_upwards [component_mem hs p] with y hy
  intro _ hz
  have h0 : (onOpen R s).germ y = 0 := by rw [stalkOn_eq,hz,map_zero]
  exact he (zero_on hs isPreconnected_connectedComponent hy h0 p mem_connectedComponent)

theorem extend (h : IsComplexManifold R) {a : LocalRing R x} (ha : a ≠ 0) :
    ∃ (V : Opens R.space) (hv : x ∈ V) (s : Sections R.space V),
      Regular R s ∧ germAt R hv s = a := by
  obtain ⟨U,hu,s,he⟩ := R.space.presheaf.exists_germ_eq a
  have hn : germAt R hu s ≠ 0 := fun h0 ↦ ha (he.symm.trans h0)
  obtain ⟨W,e,ho,hw⟩ := mem_nhds_iff.mp (nonzero_near h hu hn)
  let V : Opens R.space := ⟨W,ho⟩
  refine ⟨U ⊓ V,⟨hu,hw⟩,cut inf_le_left s,(regular_iff h).mpr fun p ↦ ?_,?_⟩
  · rw [germ_cut]
    exact e p.property.2 _
  rw [germ_cut]
  exact he

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
