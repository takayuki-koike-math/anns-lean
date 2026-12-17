module

public import ANNS.ChapterIII.BlowupTransport

/-! # ANNS III.2.15. Incidence of each transported line, including at zero. -/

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

variable (d a : Center A p n)

def direction (z : c.space) : Direction n := line (basis n) (c.inner z)

theorem mem_direction (z : c.space) :
    c.e (c.proj z) ∈ (c.direction z).submodule := by
  rw [← c.chart_proj]
  exact incident (basis n) (c.inner z)

theorem direction_regular {z : c.space} (hz : z ∈ c.inner.source) :
    c.atlas.RegularAt (ProjectiveAtlas.standard n) c.direction z :=
  (projection (basis n) _).comp (c.inner_hol hz)

omit [T1Space X] in
theorem line_tangent (l : Direction n) {v : H (n+1)} (hv : v ∈ l.submodule) :
    c.tangent d v ∈ ((c.projective d).e l).submodule := by
  induction l using Projectivization.ind with
  | h u hu =>
    rw [Projectivization.submodule_mk,Submodule.mem_span_singleton] at hv
    obtain ⟨t,rfl⟩ := hv
    rw [map_smul,projective,ProjectiveAtlas.change_mk]
    exact Submodule.smul_mem _ _ (mem_line _ _)

theorem line_factor {L : H (n+1) → H (n+1) →L[ℂ] H (n+1)}
    (h0 : L 0 = fderiv ℂ (c.transition d) 0)
    (he : ∀ u, L u u = c.transition d u)
    {z : c.space} (hz : z ∈ c.inner.source) {v : H (n+1)}
    (hv : v ∈ (c.direction z).submodule) :
    L (c.e (c.proj z)) v ∈ (d.direction (c.transport d z)).submodule := by
  by_cases h : c.proj z = p
  · rw [h,c.zero,h0,← c.tangent_eq]
    obtain ⟨l,rfl⟩ : z ∈ Set.range c.exceptional := by rw [← c.over_center]; exact h
    exact c.line_tangent d l hv
  have hn := mt (c.eq_iff (c.in_inner.mp hz)).mp h
  rw [← line_eq hn (c.mem_direction z),Projectivization.submodule_mk,
    Submodule.mem_span_singleton] at hv
  obtain ⟨t,rfl⟩ := hv
  rw [map_smul,he,transition,Function.comp_apply,c.e.left_inv (c.in_inner.mp hz),
    ← c.transport_proj d z]
  exact Submodule.smul_mem _ _ (d.mem_direction _)

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
