module

public import ANNS.ChapterI.FlatLinearGroup

/-! # Constructed identity flat data for any manifold

One global identity transition and the proved adapted-center construction
provide the auxiliary native atlas. This is a definition, not a geometric
cover or bundle-existence hypothesis in the scalar de Rham comparison.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Bundle
open scoped ContDiff Manifold

namespace ANNS.NativeIdentityCanonical

variable (M : Type*) [TopologicalSpace M] (r : ℕ)

def cocycle : CousinData.Cocycle PUnit.{1} M (FlatLinearGroup.LinearGroup r) where
  U _ := univ
  isOpen_U _ := isOpen_univ
  cover _ := ⟨PUnit.unit,trivial⟩
  transition _ _ _ := 1
  continuousOn_transition _ _ := continuous_const.continuousOn
  cocycle _ _ _ _ _ _ _ := one_mul 1

theorem flat : (cocycle M r).IsFlat := fun _ _ ↦ IsLocallyConstant.const 1

theorem transitions (i j : PUnit.{1}) (x : M) (_ : x ∈ (cocycle M r).U i)
    (_ : x ∈ (cocycle M r).U j) : (cocycle M r).transition i j x=1 := rfl

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M]

def atlas : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ)
    ((cocycle M r).NativeFiber (F := Fin r → ℂ) (flat M r)) :=
  FlatLinearGroup.adaptedCenters (E := E) (cocycle M r) (flat M r)

end ANNS.NativeIdentityCanonical
