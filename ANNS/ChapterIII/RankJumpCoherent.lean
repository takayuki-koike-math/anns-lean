module

public import ANNS.ChapterIII.RankJumpObstructions
public import ANNS.ChapterIII.BundleCoherence

/-! # ANNS III.2.13 and III.2.16. A coherent cokernel having no local basis -/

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

open Coherence

theorem coherent : Coherent C :=
  L.coherent.cokernel φ L.coherent.1

theorem counterexample :
    Coherent C ∧ C.IsFiniteType ∧ ¬ Modules.LocallyFree C :=
  ⟨coherent,finite_type,not_free⟩

/-- Even a single continuous local section through the nonzero vector 1 in
the exceptional kernel is impossible. -/
theorem no_kernel_trivialization {I : Type} (B : ℂ → I → H 1)
    (hc : ∀ i, ContinuousAt (fun z ↦ B z i) 0)
    (h : ∀ᶠ z in 𝓝 0, Set.range (B z) = (LinearMap.ker (multiply z) : Set (H 1))) :
    False := by
  have hv : (fun _ ↦ (1 : ℂ)) ∈ Set.range (B 0) := by
    rw [h.self_of_nhds]
    exact LinearMap.mem_ker.mpr (by simp [multiply])
  obtain ⟨i,hi⟩ := hv
  have hz := no_continuous_kernel_section _ (hc i) (h.mono fun z he ↦
    show B z i ∈ (LinearMap.ker (multiply z) : Set (H 1)) from he ▸ Set.mem_range_self i)
  exact one_ne_zero (congrFun (hi.symm.trans hz) 0)

/-- Compatibility with multiplication of sections already gives a rank jump. -/
theorem scalar_obstruction :
    L.Restricted L (fun _ ↦ LinearMap.id) ∧
      ¬ L.Restricted L (fun z ↦ z • (LinearMap.id : H 1 →ₗ[ℂ] H 1)) :=
  ⟨L.restricted_of_injective L L.identity_map (fun _ ↦ injective_id),not_restricted⟩

end RankJump

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
