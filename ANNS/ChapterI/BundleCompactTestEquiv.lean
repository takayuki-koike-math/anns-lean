module

public import ANNS.ChapterI.BundleOpenTestEquiv

/-! # On a compact manifold, LF tests are all smooth sections

The inverse to the actual forgetful map factors through the single
fixed-support Frechet space supported in the whole compact manifold.
Both directions are proved continuous; no equality of topologies is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)


def supportedUnivEquiv : C.supported (Set.univ : Set M) ≃L[ℂ] C.compatible where
  toFun f := f.val
  invFun f := ⟨f,fun x hx ↦ False.elim (hx (Set.mem_univ x))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

variable [CompactSpace M]

def compactWholeSupport : OpenSupport (⊤ : Opens M) :=
  ⟨⟨Set.univ,isCompact_univ⟩,subset_rfl⟩

def openTopOnCompactEquiv : C.OpenTestSpace ⊤ ≃L[ℂ] C.compatible where
  toFun f := f.val
  invFun f := C.openStageInclusion ⊤ (compactWholeSupport (M := M)) (C.supportedUnivEquiv.symm f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (C.openTestForget ⊤).continuous
  continuous_invFun := (C.openStageInclusion ⊤ (compactWholeSupport (M := M))).continuous.comp
    C.supportedUnivEquiv.symm.continuous

theorem openTopOnCompactEquiv_apply (f : C.OpenTestSpace ⊤) : C.openTopOnCompactEquiv f=f.val := rfl

theorem openTopOnCompactEquiv_symm_val (f : C.compatible) : (C.openTopOnCompactEquiv.symm f).val=f := rfl

def testSpaceOnCompactEquiv (K : CompactExhaustion M) : C.TestSpace K ≃L[ℂ] C.compatible :=
  (C.openTopEquiv K).symm.trans C.openTopOnCompactEquiv

theorem testSpaceOnCompactEquiv_apply (K : CompactExhaustion M) (f : C.TestSpace K) :
    C.testSpaceOnCompactEquiv K f=f.val := rfl

theorem testSpaceOnCompactEquiv_symm_val (K : CompactExhaustion M) (f : C.compatible) :
    ((C.testSpaceOnCompactEquiv K).symm f).val=f := rfl

end ANNS.SmoothBundle.CoordinateCover
