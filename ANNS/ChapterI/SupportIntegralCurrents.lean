module

public import ANNS.ChapterI.BundleKernelCurrents

/-! # From compatible fixed-support integrals to actual bundle LF currents

Continuity of every fixed-support integral and equality on common supported
sections suffice. Applications below supply both properties by proved
manifold pullback integrals; neither property is an external mathematical input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Topology TopologicalSpace
open scoped Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (J : Compacts M → C.compatible →L[ℂ] ℂ)
    (hJ : ∀ (K L : Compacts M) (f : C.compatible),
      f ∈ C.supported K → f ∈ C.supported L → J K f=J L f)

def supportedIntegralValue (f : C.compactSections) : ℂ := J (C.sectionCarrier f) f.val

include hJ in
theorem supportedIntegralValue_eq (f : C.compactSections) (K : Compacts M)
    (hf : f.val ∈ C.supported K) : C.supportedIntegralValue J f=J K f.val :=
  hJ _ _ _ (C.sectionCarrier_supported f) hf

def supportedIntegralLM : C.compactSections →ₗ[ℂ] ℂ where
  toFun := C.supportedIntegralValue J
  map_add' f g := by
    let K := C.sectionCarrier f ⊔ C.sectionCarrier g
    have hf : f.val ∈ C.supported K := fun x hx ↦
      C.sectionCarrier_supported f x (fun h ↦ hx (Or.inl h))
    have hg : g.val ∈ C.supported K := fun x hx ↦
      C.sectionCarrier_supported g x (fun h ↦ hx (Or.inr h))
    rw [C.supportedIntegralValue_eq J hJ (f+g) K ((C.supported K).add_mem hf hg),
      C.supportedIntegralValue_eq J hJ f K hf,C.supportedIntegralValue_eq J hJ g K hg]
    exact (J K).map_add f.val g.val
  map_smul' z f := by
    have hf := C.sectionCarrier_supported f
    rw [C.supportedIntegralValue_eq J hJ (z • f) (C.sectionCarrier f)
      ((C.supported (C.sectionCarrier f)).smul_mem z hf),
      C.supportedIntegralValue_eq J hJ f (C.sectionCarrier f) hf]
    exact (J (C.sectionCarrier f)).map_smul z f.val

def supportedIntegralCurrent (K : CompactExhaustion M) : StrongDual ℂ (C.TestSpace K) where
  toLinearMap := C.supportedIntegralLM J hJ
  cont := by
    apply (C.testSpace_continuous_iff K (C.supportedIntegralLM J hJ)).mpr
    intro n
    have hc := (J ⟨K n,K.isCompact n⟩).continuous.comp (C.supported (K n)).subtypeL.continuous
    apply hc.congr
    intro f
    exact (C.supportedIntegralValue_eq J hJ (C.stageInclusion K n f) ⟨K n,K.isCompact n⟩ f.property).symm

theorem supportedIntegralCurrent_apply (K : CompactExhaustion M) (f : C.TestSpace K)
    (L : Compacts M) (hf : f.val ∈ C.supported L) : C.supportedIntegralCurrent J hJ K f=J L f.val :=
  C.supportedIntegralValue_eq J hJ f L hf

theorem supportedIntegralCurrent_change_exhaustion (K L : CompactExhaustion M) (f : C.TestSpace K) :
    C.supportedIntegralCurrent J hJ L (C.changeExhaustion K L f)=C.supportedIntegralCurrent J hJ K f := rfl

end ANNS.SmoothBundle.CoordinateCover
