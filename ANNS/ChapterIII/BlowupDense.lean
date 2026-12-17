module

public import ANNS.ChapterIII.BlowupOver

/-! # ANNS III.2.15. Density of the isomorphism locus and uniqueness over the base. -/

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

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

namespace Center

variable (c : Center A p n)

open Tautological

variable [T1Space X]

theorem dense : Dense (c.divisorᶜ : Set c.space) := by
  intro z
  by_cases hz : z ∈ c.divisor
  · let a := c.adapted ⟨z,hz⟩
    apply mem_closure_iff_frequently.mpr
    intro hd
    have he : (Slice.last n 1 : H (n+1) → H 1) =ᶠ[𝓝 (a.e z)] Function.const _ 0 := by
      filter_upwards [(a.e.tendsto_symm a.mem).eventually hd,
        a.e.open_target.eventually_mem (a.e.map_source a.mem)] with y hy ht
      have h := (a.locus (a.e.symm y) (a.e.map_target ht)).mp (not_not.mp hy)
      rw [a.e.right_inv ht] at h
      exact h
    have hL := he.fderiv_eq (𝕜 := ℂ)
    rw [(Slice.last n 1).hasFDerivAt.fderiv,fderiv_const] at hL
    obtain ⟨w,hw⟩ := Slice.surjective n 1 (1 : H 1)
    rw [hL] at hw
    exact zero_ne_one (congrFun hw 0)
  exact subset_closure hz

theorem dimension_at (z : c.space) : c.atlas.dim z = A.dim (c.proj z) := by
  by_cases h : c.proj z = p
  · rw [h,c.dimension]
    exact (c.dimensions ⟨z,h⟩).2.2
  exact c.offIso.dim_eq ⟨z,h⟩

theorem pure (h : A.Pure (n+1)) : c.atlas.Pure (n+1) :=
  fun z ↦ (c.dimension_at z).trans (h _)

end Center

namespace Center

variable [T2Space X] (c d : Center A p n)

theorem compare_unique {f : c.space → d.space} (hf : Continuous f)
    (he : ∀ z, d.proj (f z) = c.proj z) : f = (c.compare d).e := by
  let := d.separated
  have hh := isClosed_eq hf (c.transport_regular d).continuous
  have hs : c.divisorᶜ ⊆ {z | f z = c.transport d z} := by
    intro z hz
    exact d.outer.injOn (d.in_outer.mpr (by rw [he]; exact hz))
      (d.in_outer.mpr (by rw [c.transport_proj]; exact hz))
      ((he z).trans (c.transport_proj d z).symm)
  exact funext fun z ↦ closure_minimal hs hh (c.dense z)

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
