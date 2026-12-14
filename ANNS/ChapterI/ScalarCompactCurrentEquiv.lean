module

public import ANNS.ChapterI.BundleCompactTestEquiv
public import ANNS.ChapterI.ManifoldCurrentComplex
public import ANNS.ChapterI.ManifoldExteriorCoverChanges

/-! # The original scalar LF currents and compact currents on a compact base

The map is restriction to the actual test forms and its inverse uses the
proved identity of the LF test topology with all smooth forms. The actual
signed current differential commutes with these continuous equivalences.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldCurrents
open ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M)

local instance scalarCompactCurrentModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance scalarCompactCurrentModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance scalarCompactCurrentModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance scalarCompactCurrentFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance
local instance scalarCompactCurrentSMul (p : ℕ) : ContinuousSMul ℂ (ManifoldCompactDeRham.Space A K p) :=
  (A.formCover (Fin p)).testSpace_continuousSMul_complex K

def scalarCompactTestEquiv (p : ℕ) : ManifoldCompactDeRham.Space A K p ≃L[ℂ] ManifoldDeRham.Space A p :=
  (A.formCover (Fin p)).testSpaceOnCompactEquiv K

def scalarCompactCurrentEquiv (p : ℕ) : StrongDual ℂ (ManifoldDeRham.Space A p) ≃L[ℂ] Current A K p where
  toFun := Distribution.extend (scalarCompactTestEquiv A K p).toContinuousLinearMap
  invFun := Distribution.extend (scalarCompactTestEquiv A K p).symm.toContinuousLinearMap
  left_inv T := by
    apply ContinuousLinearMap.ext
    intro α
    change T (scalarCompactTestEquiv A K p ((scalarCompactTestEquiv A K p).symm α))=T α
    rw [ContinuousLinearEquiv.apply_symm_apply]
  right_inv T := by
    apply ContinuousLinearMap.ext
    intro α
    change T ((scalarCompactTestEquiv A K p).symm (scalarCompactTestEquiv A K p α))=T α
    rw [ContinuousLinearEquiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (Distribution.extend (scalarCompactTestEquiv A K p).toContinuousLinearMap).continuous
  continuous_invFun := (Distribution.extend (scalarCompactTestEquiv A K p).symm.toContinuousLinearMap).continuous

omit [T2Space M] in
theorem scalarCompactCurrentEquiv_apply (p : ℕ) (T : StrongDual ℂ (ManifoldDeRham.Space A p))
    (α : ManifoldCompactDeRham.Space A K p) : scalarCompactCurrentEquiv A K p T α=T α.val := rfl

theorem scalarCompactCurrentEquiv_d (p q : ℕ) (T : StrongDual ℂ (ManifoldDeRham.Space A (p+1))) :
    scalarCompactCurrentEquiv A K p (compactCurrentD A q T)=
      currentD A K q (scalarCompactCurrentEquiv A K (p+1) T) := rfl

end ANNS.ManifoldCurrents
