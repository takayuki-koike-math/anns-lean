module

public import ANNS.ChapterIII.MixedDimension

/-! # ANNS III.2.41. The jump at the vertex prevents a smooth chart there -/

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

namespace Dimension

open Branches
open scoped ENat

namespace Mixed

open Atlas

theorem line_continuous : Continuous (fun z : ℂ ↦ (onLine z : M.object.space)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases hi : i = 2
  · simp only [ite_eq_left hi]
    exact continuous_id
  simp only [ite_eq_right hi]
  exact continuous_const

theorem line_zero : onLine 0 = vertex := by
  apply Subtype.ext
  change (fun i : Fin 3 ↦ if i = 2 then (0:ℂ) else 0) = (0 : H 3)
  funext i
  split <;> rfl

theorem singular : SingularAt M.object vertex := by
  rintro ⟨n,U,V,hv,e⟩
  have hn : localDim M.object vertex = n := Dimension.smooth ⟨U,V,hv,e⟩
  have h : ∀ᶠ z in 𝓝[≠] (0:ℂ), (onLine z : M.object.space) ∈ U :=
    line_continuous.continuousWithinAt (U.isOpen.mem_nhds (line_zero.symm ▸ hv))
  have h' : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z,hz,hu⟩ := (h'.and h).exists
  have hq : localDim M.object (onLine z) = n := Dimension.smooth ⟨U,V,hu,e⟩
  have e' := (line_dim hz).symm.trans (hq.trans (hn.symm.trans vertex_dim))
  norm_num at e'

end Mixed

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
