module

public import ANNS.ChapterI.NativeOpenRegularNaturality
public import ANNS.ChapterI.NativeOpenConnectionLocality
public import ANNS.ChapterI.BundleOpenConnection
public import ANNS.ChapterI.RegularCurrentConnection

/-! # I.8.53: the actual local integration map intertwines connections

No global extension of the local form is assumed. The constructed cutoff
extension agrees near the compact test support, where locality identifies
the two derivatives. The proved global formal-adjoint formula therefore
gives the local formula, including the ANNS sign (-1)^(p+1).
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeRegularCurrent
open BundleConnection ExteriorFormalAdjoint

variable {p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space p q) M]
    [IsManifold 𝓘(ℝ,Space p q) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Space p q)]
    (A : SmoothBundle.AdaptedCenters (E := Space p q) (Fin r → ℂ) B)
    (Γ : PrimalAtlas A) (O : OrientedAtlasIntegral.OrientedCover A.chart) (U : Opens M)

local instance (k : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := Space p q) B (Fin k) x) := fun _ ↦ inferInstance

theorem open_integral_adjoint (α : Primal.Open.Space A U p) (f : BundleConnection.Forms A q)
    (L : Compacts M) (hLU : (L : Set M) ⊆ U) (hf : f ∈ (A.formCover (Fin q)).supported L) :
    A.coefficientCover.formIntegral (leftBasis p q) (Primal.Open.d A Γ U p α).val
        ((A.formCover (Fin q)).glue f) volume O L=
      (-1 : ℂ)^(p+1)*A.coefficientCover.formIntegral (rightBasis p q) α.val
        ((A.formCover (Fin (q+1))).glue (smoothD A (dualAtlas A Γ) f)) volume O L := by
  let β := Primal.Open.compactExtension A U L hLU p α
  have hDf := smoothD_supported A (dualAtlas A Γ) L.isCompact.isClosed f hf
  have hL : A.coefficientCover.formIntegral (leftBasis p q) (Primal.Open.d A Γ U p α).val
      ((A.formCover (Fin q)).glue f) volume O L=
      A.coefficientCover.formIntegral (leftBasis p q) (Primal.sectionD A Γ β.val)
        ((A.formCover (Fin q)).glue f) volume O L :=
    integral_congr_on_support A (leftBasis p q) volume O _ _ f L hf
      (fun _ hx ↦ (Primal.Open.compactExtension_d A Γ U L hLU α hx).symm)
  have hR : A.coefficientCover.formIntegral (rightBasis p q) β.val
      ((A.formCover (Fin (q+1))).glue (smoothD A (dualAtlas A Γ) f)) volume O L=
      A.coefficientCover.formIntegral (rightBasis p q) α.val
        ((A.formCover (Fin (q+1))).glue (smoothD A (dualAtlas A Γ) f)) volume O L :=
    integral_congr_on_support A (rightBasis p q) volume O _ α.val _ L hDf
      (fun _ hx ↦ Primal.Open.compactExtension_on A U L hLU p α hx)
  rw [hL,connection_formal_adjoint A Γ β.val ((A.formCover (Fin q)).glue f)
    β.property (coordinate_smooth A f) O L hf,← smoothD_glue,hR]

theorem openCurrent_d (K : CompactExhaustion M) (α : Primal.Open.Space A U p) :
    (-1 : ℂ)^(p+1) • Distribution.extend (openTestD A (dualAtlas A Γ) U q)
      (openCurrent A (rightBasis p q) volume O K U α)=
        openCurrent A (leftBasis p q) volume O K U (Primal.Open.d A Γ U p α) := by
  apply ContinuousLinearMap.ext
  intro f
  let C := A.formCover (Fin q)
  let L := C.openCarrier U f
  have hLU := C.openCarrier_inside U f
  have hf := C.openCarrier_supported U f
  have hDf : (openTestD A (dualAtlas A Γ) U q f).val ∈ (A.formCover (Fin (q+1))).supported L :=
    smoothD_supported A (dualAtlas A Γ) L.isCompact.isClosed f.val hf
  change (-1 : ℂ)^(p+1)*openCurrent A (rightBasis p q) volume O K U α
      (openTestD A (dualAtlas A Γ) U q f)=_
  rw [openCurrent_apply A (rightBasis p q) volume O K U α _ L hLU hDf,
    openCurrent_apply A (leftBasis p q) volume O K U _ f L hLU hf]
  exact (open_integral_adjoint A Γ O U α f.val L hLU hf).symm

end ANNS.NativeRegularCurrent
