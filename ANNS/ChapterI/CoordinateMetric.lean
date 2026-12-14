module

public import ANNS.ChapterI.NormalNeighborhood
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # I.8.3–6. The metric and its musical isomorphism in a coordinate domain -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.NormalGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Dual E

structure MetricData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  domain : Set E
  isOpen : IsOpen domain
  g : E → Form E
  smooth : ContDiffOn ℝ ∞ g domain
  symmetric : ∀ x ∈ domain, ∀ u v, g x u v=g x v u
  positive : ∀ x ∈ domain, ∀ v, v ≠ 0 → 0<g x v v

namespace MetricData

variable {m : MetricData E} {x : E}

theorem smooth_at (hx : x ∈ m.domain) : ContDiffAt ℝ ∞ m.g x :=
  m.smooth.contDiffAt (m.isOpen.mem_nhds hx)

theorem injective (hx : x ∈ m.domain) : Injective (m.g x) := by
  intro u v he
  by_contra hh
  have hp := m.positive x hx _ (sub_ne_zero.mpr hh)
  rw [map_sub (m.g x),he,sub_self,zero_apply] at hp
  exact (lt_irrefl (0:ℝ)) hp

variable [FiniteDimensional ℝ E]

theorem metric_invertible (hx : x ∈ m.domain) : (m.g x).IsInvertible := by
  let e : Dual E ≃ₗ[ℝ] Module.Dual ℝ E := LinearMap.toContinuousLinearMap.symm
  have hr : Module.finrank ℝ E=Module.finrank ℝ (Dual E) := by
    rw [e.finrank_eq];exact Subspace.dual_finrank_eq.symm
  have hb : Bijective (m.g x).toLinearMap :=
    ⟨injective hx,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp (injective hx)⟩
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩

theorem inverse_smooth (hx : x ∈ m.domain) : ContDiffAt ℝ ∞ (fun y ↦ (m.g y).inverse) x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact (metric_invertible hx).contDiffAt_map_inverse.comp x (smooth_at hx)

theorem pair_inverse (hx : x ∈ m.domain) (u : Dual E) (v : E) :
    m.g x ((m.g x).inverse u) v=u v := by
  have he := (metric_invertible hx).self_comp_inverse
  exact congrArg (fun L : Dual E →L[ℝ] Dual E ↦ L u v) he

end MetricData

end ANNS.NormalGeometry
