module

public import ANNS.ChapterIII.RealWeyl

/-! # ANNS III.2.114. Continuous substitution on test functions by a real linear equivalence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open ComplexGeometry.Atlas.Paired
open scoped ComplexOrder
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

open ANNS.TestFunctions

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Opens E} {D' : Opens F}

theorem support_substitute (L : E ≃L[ℝ] F) (φ : Space D') :
    tsupport (φ ∘ L) ⊆ L.symm '' tsupport φ :=
  fun x hx ↦ ⟨L x,tsupport_comp_subset_preimage _ L.continuous hx,L.symm_apply_apply x⟩

def realTestLM (L : E ≃L[ℝ] F) (h : MapsTo L.symm D' D) : Space D' →ₗ[ℂ] Space D where
  toFun φ := ⟨φ ∘ L,φ.contDiff.comp L.contDiff,
    (φ.hasCompactSupport.image L.symm.continuous).of_isClosed_subset
      (isClosed_tsupport _) (support_substitute L φ),
    (support_substitute L φ).trans (image_subset_iff.mpr (h.mono_left φ.tsupport_subset))⟩
  map_add' _ _ := TestFunction.ext fun _ ↦ rfl
  map_smul' _ _ := TestFunction.ext fun _ ↦ rfl

def realTest (L : E ≃L[ℝ] F) (h : MapsTo L.symm D' D) : Space D' →L[ℂ] Space D where
  toLinearMap := realTestLM L h
  cont := by
    apply ANNS.VectorTestFunctions.continuous_of_fixedSupport
    · intro K hK
      refine ⟨⟨L.symm '' K,K.isCompact.image L.symm.continuous⟩,
        image_subset_iff.mpr (h.mono_left hK),?_⟩
      intro φ
      exact (support_substitute L (TestFunction.ofSupportedIn hK φ)).trans
        (image_mono φ.tsupport_subset)
    · intro K hK y
      exact continuous_eval_const (L y)

theorem realTest_apply (L : E ≃L[ℝ] F) (h : MapsTo L.symm D' D) (φ : Space D') :
    ⇑(realTest L h φ) = φ ∘ L := rfl

end ANNS.ChapterIII.LocalDolbeault
