module

public import ANNS.ChapterI.ComplexAlternatingBundle
public import ANNS.ChapterI.ChartTangentMaps

/-! # Actual dual-valued alternating tangent-form bundles

The fibers are real continuous alternating maps on the actual tangent spaces,
with values in the complex duals of the actual coefficient fibers. Both the
complex vector-bundle structure and the real smooth structure are proved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.DualFormBundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (B : M → Type*) [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace F B)] [FiberBundle F B]
    [VectorBundle ℂ F B] [VectorBundle ℝ F B] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]

abbrev DualModel := F →L[ℂ] ℂ
abbrev DualFiber := fun x ↦ B x →L[ℂ] ℂ

local instance instDualFormBundleLocal1 : MemTrivializationAtlas (Trivial.trivialization M ℂ) := ⟨rfl⟩

instance dual_realVectorBundle : VectorBundle ℝ (DualModel F) (DualFiber B) :=
  ComplexBundle.realHomVectorBundle (F := F) (G := ℂ) (B := B) (D := Trivial M ℂ)

instance dual_smoothVectorBundle : ContMDiffVectorBundle ∞ (DualModel F) (DualFiber B) 𝓘(ℝ,E) :=
  ComplexBundle.smoothHomVectorBundle (F := F) (G := ℂ) (B := B) (D := Trivial M ℂ) 𝓘(ℝ,E)

variable (κ : Type*) [Fintype κ]

abbrev Model := E [⋀^κ]→L[ℝ] DualModel F
abbrev Fiber := fun x ↦ TangentSpace 𝓘(ℝ,E) x [⋀^κ]→L[ℝ] DualFiber B x

instance model_finiteDimensional : FiniteDimensional ℂ (Model (E := E) F κ) :=
  ExteriorPairing.finiteDimensional_form

instance complexVectorBundle : VectorBundle ℂ (Model (E := E) F κ) (Fiber (E := E) B κ) :=
  ComplexBundle.alternatingVectorBundle

instance smoothVectorBundle : ContMDiffVectorBundle ∞ (Model (E := E) F κ) (Fiber (E := E) B κ) 𝓘(ℝ,E) :=
  inferInstance

def trivialization (x : M) :
    Trivialization (Model (E := E) F κ) (π (Model (E := E) F κ) (Fiber (E := E) B κ)) :=
  (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).continuousAlternatingMap ℝ κ
    ((trivializationAt F B x).continuousLinearMap (RingHom.id ℂ) (Trivial.trivialization M ℂ))

instance trivialization_mem (x : M) : MemTrivializationAtlas (trivialization (E := E) F B κ x) := by
  unfold trivialization
  infer_instance

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F] [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ F B] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)] in
theorem trivialization_baseSet (x : M) :
    (trivialization (E := E) F B κ x).baseSet=(chartAt E x).source ∩ (trivializationAt F B x).baseSet := by
  simp [trivialization]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F] [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ F B] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)] in
theorem trivialization_apply (x y : M)
    (hy : y ∈ (trivializationAt F B x).baseSet)
    (η : Fiber (E := E) B κ y) (v : κ → E) (z : F) :
    (trivialization (E := E) F B κ x ⟨y,η⟩).2 v z=
      η ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).symmL ℝ y ∘ v)
        ((trivializationAt F B x).symmL ℂ y z) := by
  let d := (trivializationAt F B x).continuousLinearMap (RingHom.id ℂ) (Trivial.trivialization M ℂ)
  have hd : y ∈ d.baseSet := ⟨hy,mem_univ y⟩
  change (d.continuousLinearMapAt ℝ y)
    (η ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).symmL ℝ y ∘ v)) z=_
  rw [d.continuousLinearMapAt_apply_of_mem ℝ hd]
  change ((Trivial.trivialization M ℂ).continuousLinearMapAt ℂ y)
    (η ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).symmL ℝ y ∘ v)
      ((trivializationAt F B x).symmL ℂ y z))=_
  rw [(Trivial.trivialization M ℂ).continuousLinearMapAt_apply_of_mem ℂ (mem_univ y)]
  rfl

end ANNS.DualFormBundle
