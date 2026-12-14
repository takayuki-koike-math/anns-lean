module

public import ANNS.ChapterI.HodgeGeometry
public import ANNS.ChapterI.HodgeSupport
public import ANNS.ChapterI.EllipticCoordinateDescent
public import ANNS.ChapterI.EllipticPointProduct

/-! # Construct the local adjoint of any first-order bundle operator between forms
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
    [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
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

variable (P : Operator A p q 1)

def transpose (j : A.Index) : System n (rank n r q) (rank n r p) 1 :=
  (P.matrix j).dagger (G.block p j) (G.block q j)

theorem transpose_smooth (j : A.Index) : (transpose G P j).Smooth (A.chart j).target :=
  (P.smooth j).dagger (A.chart j).open_target (G.weight p j) (G.weight q j)

def transposeColumn (f : Forms A q) (j : A.Index) : Chart n → Column n r p :=
  (transpose G P j).act ((A.formCover (Fin q)).coordinateValue f j)

theorem transposeColumn_smooth (f : Forms A q) (j : A.Index) :
    ContDiffOn ℝ ∞ (transposeColumn G P f j) (A.chart j).target :=
  System.smooth_act (A.chart j).open_target (transpose_smooth G P j)
    ((A.formCover (Fin q)).coordinateValue_smooth f j)

def Geometry.pair [MeasurableSpace M] (μ : Measure M) (f v : Forms A p) : ℂ :=
  (A.formCover (Fin p)).paired (G.metric p) μ f v

end ANNS.Hodge
