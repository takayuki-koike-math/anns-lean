module

public import ANNS.ChapterI.PrincipalSymbolIndependence
public import ANNS.ChapterI.CotangentSmoothCoordinates
public import ANNS.ChapterI.ComplexHomBundle
public import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! # Smooth principal-symbol matrices on the native cotangent bundle

Every entry is a finite polynomial in the genuine covector coordinates,
with the smooth coefficients defining the differential operator.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.CoordinatePDE

def matrixToCLM (r : ℕ) : (Fin r → Fin r → ℂ) →L[ℝ] ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) := by
  let L : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) :=
    (LinearMap.toContinuousLinearMap : ((Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)) ≃ₗ[ℂ]
      ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))).toLinearMap.comp Matrix.toLin'.toLinearMap
  exact (L.restrictScalars ℝ).toContinuousLinearMap

theorem matrixToCLM_apply (r : ℕ) (A : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (a : Fin r) :
    matrixToCLM r A v a=∑ b,A a b*v b := rfl

theorem monomial_smooth {n m : ℕ} (α : SmoothPartials.MultiIndex n m) :
    ContDiff ℝ ∞ (monomial α) := by
  apply contDiff_prod
  intro i _
  exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) i).pow _

end ANNS.CoordinatePDE

namespace ANNS.SmoothBundle.CoordinateCover

local instance complex_smooth_mul : ContMDiffMul 𝓘(ℝ,ℂ) ∞ ℂ where
  contMDiff_mul := by
    exact (show ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.1*z.2) from
      contDiff_fst.mul contDiff_snd).comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd)

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {m : ℕ} (P : C.DifferentialOperator m)

def principalMatrix (j : C.Index) (p : CotangentCoordinates.Space (E := Fin n → ℝ) (M := M)) :
    Fin r → Fin r → ℂ :=
  CoordinatePDE.symbolMatrix (P.coefficients j) (C.chart j p.proj)
    (C.covectorCoordinates j p.proj p.snd)

theorem principalMatrix_contMDiffAt (j : C.Index)
    (p : CotangentCoordinates.Space (E := Fin n → ℝ) (M := M))
    (hp : p.proj ∈ (C.chart j).source) :
    ContMDiffAt (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,CotangentCoordinates.Model (E := Fin n → ℝ)))
      𝓘(ℝ,Fin r → Fin r → ℂ) ∞ (C.principalMatrix P j) p := by
  have hbase : ContMDiffAt
      (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,CotangentCoordinates.Model (E := Fin n → ℝ)))
      𝓘(ℝ,Fin n → ℝ) ∞
      (fun q : CotangentCoordinates.Space (E := Fin n → ℝ) (M := M) ↦ q.proj) p :=
    Bundle.contMDiffAt_proj _
  have hchart := (contMDiffAt_of_mem_maximalAtlas (C.chart_smooth j) hp).comp p hbase
  have hξ : ContMDiffAt
      (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,CotangentCoordinates.Model (E := Fin n → ℝ)))
      𝓘(ℝ,Fin n → ℂ) ∞
      (fun q : CotangentCoordinates.Space (E := Fin n → ℝ) (M := M) ↦ C.covectorCoordinates j q.proj q.snd) p := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    exact CotangentCoordinates.coordinate_apply_contMDiffAt (C.chart j) (C.chart_smooth j)
      (Pi.basisFun ℝ (Fin n) i) p hp
  apply contMDiffAt_pi_module_iff.mpr
  intro a
  apply contMDiffAt_pi_module_iff.mpr
  intro b
  simp only [principalMatrix,CoordinatePDE.symbolMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  change ContMDiffAt
    (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,CotangentCoordinates.Model (E := Fin n → ℝ))) 𝓘(ℝ,ℂ) ∞ (fun q ↦
    ∑ α : SmoothPartials.MultiIndex n m,CoordinatePDE.monomial α (C.covectorCoordinates j q.proj q.snd)*
      P.coefficients j ⟨Fin.last m,α⟩ (C.chart j q.proj) a b) p
  apply ContMDiffAt.sum
  intro α _
  exact ((CoordinatePDE.monomial_smooth α).contMDiff.contMDiffAt.comp p hξ).mul
    (((P.smooth j ⟨Fin.last m,α⟩ a b).contDiffAt
      ((C.chart j).open_target.mem_nhds ((C.chart j).map_source hp))).contMDiffAt.comp p hchart)

theorem principalMatrixCLM_contMDiffAt (j : C.Index)
    (p : CotangentCoordinates.Space (E := Fin n → ℝ) (M := M))
    (hp : p.proj ∈ (C.chart j).source) :
    ContMDiffAt (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,CotangentCoordinates.Model (E := Fin n → ℝ)))
      𝓘(ℝ,(Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) ∞
      (fun q ↦ CoordinatePDE.matrixToCLM r (C.principalMatrix P j q)) p :=
  (CoordinatePDE.matrixToCLM r).contMDiff.contMDiffAt.comp p (C.principalMatrix_contMDiffAt P j p hp)

end ANNS.SmoothBundle.CoordinateCover
