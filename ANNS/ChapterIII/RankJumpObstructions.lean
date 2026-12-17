module

public import ANNS.ChapterIII.RankJumpCokernel
public import ANNS.ChapterII.FreeExactFiniteType
public import ANNS.ChapterII.FreeGermsFinite

/-! # ANNS III.2.13. Failure of local freeness even for arbitrary bases, and failure to preserve the kernel -/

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

namespace RankJump

open ProductBundle

set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true
open Modules Descent Descent.Frame Twist.LocalCoordinates TensorStalk

variable {U : Opens ℂ} {z : ℂ}

theorem finite_type : C.IsFiniteType :=
  FreeGerms.Sequence.quotient (cokernel.π φ) L.finite_locally_free.finiteType

theorem not_free : ¬ Modules.LocallyFree C :=
  fun h ↦ not_locally_free (FreeGerms.finite_iff_finiteType.mpr ⟨h,finite_type⟩)

theorem not_mono :
    ¬ Mono ((PointFiber.functor (S := Atlas.line.object) (0 : ℂ)).map φ) := by
  intro h
  obtain ⟨u,hu,hz⟩ := fiber_kernel_nonzero
  have hi := (ModuleCat.mono_iff_injective _).mp h
  exact hu (hi (a₁ := u) (a₂ := 0) (hz.trans (map_zero _).symm))

theorem image_not_subbundle :
    ¬ Mono ((PointFiber.functor (S := Atlas.line.object) (0 : ℂ)).map (Abelian.image.ι φ)) := by
  intro h
  apply not_mono
  rw [← factor_ι,Functor.map_comp]
  infer_instance

theorem no_continuous_kernel_section (v : ℂ → H 1) (hc : ContinuousAt v 0)
    (h : ∀ᶠ z in 𝓝 0, v z ∈ LinearMap.ker (multiply z)) :
    v 0 = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (hc.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))) tendsto_const_nhds
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hne
  exact mul_injective (show z ≠ 0 from hne)
    ((LinearMap.mem_ker.mp hz).trans (map_zero _).symm)

end RankJump

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
