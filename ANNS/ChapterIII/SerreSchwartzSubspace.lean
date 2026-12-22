module

public import ANNS.ChapterIII.SerreSchwartz

/-! # ANNS III.2.132. Subspaces, coordinate tests and products of Schwartz spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4400
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

variable {ι : Type} {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)]
    [∀ i, TopologicalSpace (Z i)]

omit [∀ i, Module ℂ (Z i)] in
theorem schwartz_of_coordinates (f : E → ∀ i, Z i) (e : Topology.IsInducing f)
    (z : f 0 = 0) (t : ∀ i, ∀ U ∈ 𝓝 (0 : Z i), Thin ((fun x => f x i) ⁻¹' U)) :
    IsSchwartz E := by
  intro U hU
  rw [e.nhds_eq_comap,z,mem_comap] at hU
  obtain ⟨V,hV,k⟩ := hU
  rw [nhds_pi,Filter.mem_pi] at hV
  obtain ⟨I,hi,W,w,h⟩ := hV
  exact (thin_finite hi (fun i => (fun x => f x i) ⁻¹' W i)
    (fun i _ => t i (W i) (w i))).mono (fun x hx => k (h hx))

theorem schwartz_pi (h : ∀ i, IsSchwartz (Z i)) : IsSchwartz (∀ i, Z i) :=
  schwartz_of_coordinates id .id rfl fun i U hu =>
    (h i U hu).preimage (ContinuousLinearMap.proj i)

theorem IsSchwartz.inducing (s : IsSchwartz F) (f : E →L[ℂ] F)
    (e : Topology.IsInducing f) : IsSchwartz E := by
  intro U hU
  rw [e.nhds_eq_comap,map_zero,mem_comap] at hU
  obtain ⟨V,hV,k⟩ := hU
  exact ((s _ hV).preimage f).mono k

theorem IsSchwartz.submodule (s : IsSchwartz E) (P : Submodule ℂ E) : IsSchwartz P :=
  s.inducing P.subtypeL .subtypeVal

end ANNS.ChapterIII.SupportDuality
