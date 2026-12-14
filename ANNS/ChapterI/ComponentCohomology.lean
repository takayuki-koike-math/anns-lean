module

public import ANNS.ChapterI.NativeScalarOpenComparison
public import ANNS.ChapterI.SeparationRank

/-! # I.8.56. Measuring components by scalar de Rham cohomology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

open scoped ContDiff Manifold
set_option synthInstance.maxHeartbeats 400000
namespace ANNS.Hypersurface

open NativeIdentityCanonical NativeOpenFlat

variable (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]


def componentEquiv (U : Opens M) :
    H E U 0 ≃ₗ[ℂ] (ConnectedComponents U → ℂ) := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  exact (ordinary E U 0).trans ((AlgebraicTopology.singularZeroComponentsEquiv U ℂ).trans
    (LinearEquiv.funCongrLeft ℂ ℂ connectedComponentsEquivZerothHomotopy))

theorem finite_components (U : Opens M) [FiniteDimensional ℂ (H E U 0)] :
    Finite (ConnectedComponents U) := by
  let e := componentEquiv E U
  let : FiniteDimensional ℂ (ConnectedComponents U → ℂ) := Module.Finite.of_surjective
    e.toLinearMap e.surjective
  let : FiniteDimensional ℂ (ConnectedComponents U →₀ ℂ) :=
    Module.Finite.of_injective (Finsupp.lcoeFun (R := ℂ) (M := ℂ))
      (fun _ _ h ↦ Finsupp.ext (congrFun h))
  exact (Finsupp.basisSingleOne (R := ℂ) (ι := ConnectedComponents U)).linearIndependent.finite

theorem component_number (U : Opens M) [Finite (ConnectedComponents U)] :
    FiniteDimensional ℂ (H E U 0) ∧ Module.finrank ℂ (H E U 0)=Nat.card (ConnectedComponents U) := by
  let := Fintype.ofFinite (ConnectedComponents U)
  let e := componentEquiv E U
  exact ⟨Module.Finite.of_injective e.toLinearMap e.injective,by
    rw [e.finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]⟩

theorem one_dimensional {U : Opens M} (hu : IsConnected (U : Set M)) :
    FiniteDimensional ℂ (H E U 0) ∧ Module.finrank ℂ (H E U 0)=1 := by
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hu
  have hn : Nat.card (ConnectedComponents U)=1 := Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance,⟨ConnectedComponents.mk (⟨_,hu.nonempty.some_mem⟩ : U)⟩⟩
  let : Finite (ConnectedComponents U) := Nat.finite_of_card_ne_zero (by omega)
  exact ⟨(component_number E U).1,(component_number E U).2.trans hn⟩

end ANNS.Hypersurface
