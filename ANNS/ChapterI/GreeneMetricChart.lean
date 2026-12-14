module

public import ANNS.ChapterI.GreeneSmoothInverseGram
public import ANNS.ChapterI.TangentDensitySmooth

/-! # The Laplace–Beltrami coefficients in tangent coordinate frames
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

variable (n) in
def gram (a : M) (y : Chart n) :=
  gramMatrix (trivializationAt (Chart n) (TangentSpace 𝓘(ℝ,Chart n)) a) ((chartAt (Chart n) a).symm y)

variable (n) in
def chartOp (a : M) : Divergence n :=
  ⟨coordinateDensity (chartAt (Chart n) a),fun z ↦ (gram n a z)⁻¹⟩

theorem gram_formula (hy : y ∈ (chartAt (Chart n) a).target) :
    gram n a y = Matrix.gram ℝ
      (fun j ↦ inverseTangent (chartAt (Chart n) a) y (Pi.basisFun ℝ (Fin n) j)) := by
  have h := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ,Chart n)) ((chartAt (Chart n) a).map_target hy)
  simp only [mfld_simps,mfderivWithin_univ] at h
  rw [(chartAt (Chart n) a).right_inv hy] at h
  have he : inverseTangent (chartAt (Chart n) a) y =
      (trivializationAt (Chart n) (TangentSpace 𝓘(ℝ,Chart n)) a).symmL ℝ ((chartAt (Chart n) a).symm y) := h.symm
  rw [he]
  rfl

theorem density_formula (hy : y ∈ (chartAt (Chart n) a).target) :
    (chartOp n a).ρ y = Real.sqrt (gram n a y).det := by
  rw [gram_formula hy]
  rfl

theorem gram_pos (hy : y ∈ (chartAt (Chart n) a).target) : (gram n a y).PosDef :=
  gramMatrix_posDef _ (by
    rw [TangentBundle.trivializationAt_baseSet]
    exact (chartAt (Chart n) a).map_target hy)

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

variable (n) in
theorem good (a : M) :
    (chartOp n a).Good (chartAt (Chart n) a).target := by
  have hg (i j : Fin n) : ContDiffOn ℝ ∞ (fun z ↦ gram n a z i j)
      (chartAt (Chart n) a).target :=
    smooth_gram_entry (trivializationAt (Chart n) (TangentSpace 𝓘(ℝ,Chart n)) a)
      (chartAt (Chart n) a) (chart_mem_maximalAtlas a)
      (by rw [TangentBundle.trivializationAt_baseSet]) _ _
  have hp : ∀ z ∈ (chartAt (Chart n) a).target,(gram n a z).PosDef := fun _ hz ↦ gram_pos hz
  refine ⟨?_,?_,inv_smooth hg hp,fun z hz ↦ (hp z hz).inv⟩
  · exact ((det_smooth hg).sqrt (fun z hz ↦ (hp z hz).det_pos.ne')).congr
      (fun _ hz ↦ density_formula hz)
  · intro z hz
    rw [density_formula hz]
    exact Real.sqrt_pos.mpr (hp z hz).det_pos

end Beltrami

end ANNS.GreeneWu
