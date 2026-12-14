module

public import ANNS.ChapterI.HodgeChartTranspose
public import ANNS.ChapterI.HodgeRealize
public import ANNS.ChapterI.EllipticVolumeSupport
public import ANNS.ChapterI.EllipticPairSeparation

/-! # ANNS I.8.60–61 — construct the global formal adjoint by local integration by parts

No transition law for the adjoint, existence of a transpose, or compactness of the base is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials BundleConnection SmoothBundle.CoordinateCover

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    {p q t m l : ℕ}

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex

attribute [local instance] altGroup

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
attribute [local instance] altNorm altComplex
variable [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable {A} (G : Geometry A)
variable [T2Space M]
variable (P : Operator A p q 1)

theorem transpose_descends (f : Forms A q) :
    ∃ g : Forms A p,∀ j,EqOn ((A.formCover (Fin p)).coordinateValue g j)
      (transposeColumn G P f j) (A.chart j).target := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let C := A.formCover (Fin p)
  let μ := A.coefficientCover.globalVolume
  have hμ : IsRiemannianVolume n μ := A.coefficientCover.globalVolume_spec
  let : IsLocallyFiniteMeasure μ := hμ.locallyFinite
  let : μ.IsOpenPosMeasure := hμ.openPos
  apply C.coordinates_descend _ (transposeColumn_smooth G P f)
  intro j k s t U ho hj hk hs ht
  apply C.paired_separates (G.metric p) μ ho
  intro v hv
  exact (germ_transpose G hμ P j f s v hj hs hv).symm.trans
    (germ_transpose G hμ P k f t v hk ht hv)

def dagger : Operator A q p 1 :=
  realizeOperator A (transpose G P) (transpose_smooth G P) (transpose_descends G P)

theorem dagger_matrix (j : A.Index) : (dagger G P).matrix j = transpose G P j := rfl

end ANNS.Hodge
