module

public import ANNS.ChapterIII.BlowupCurve

/-! # ANNS III.2.15. Failure of local biholomorphy precisely over the center in dimension at least two. -/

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

theorem noninjective (hn : 0 < n) {z : c.space} (hz : c.proj z = p)
    {U : Set c.space} (hU : U ∈ 𝓝 z) : ¬ Set.InjOn c.proj U := by
  intro h
  have ht : z ∈ c.inner.source := c.in_inner.mpr (by rw [hz]; exact c.mem)
  have hb : beta (basis n) (c.inner z) = 0 := (c.divisor_chart ht).mp hz
  refine Tautological.noninjective (basis n) hn hb
    (inter_mem (c.inner.open_target.mem_nhds (c.inner.map_source ht))
      (c.inner.tendsto_symm ht hU)) ?_
  intro v hv w hw he
  apply c.inner.symm.injOn hv.1 hw.1
  apply h hv.2 hw.2
  rw [c.proj_chart,c.proj_chart,he]

theorem local_iff (z : c.space) :
    c.atlas.LocallyBiholomorphicAt A c.proj z ↔ c.proj z ≠ p ∨ n = 0 := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inr hn
    obtain ⟨U,hu,hU⟩ := h.injective
    exact Or.inl fun hz ↦ c.noninjective (Nat.pos_of_ne_zero hn) hz hu hU
  · rintro (hz|hn)
    · exact ⟨c.offCenter,puncture p,hz,c.offIso,fun _ ↦ rfl⟩
    · subst n
      exact c.curveIso.locally z

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
