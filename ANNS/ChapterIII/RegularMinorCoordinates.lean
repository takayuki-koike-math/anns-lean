module

public import ANNS.ChapterIII.FrameGram
public import ANNS.ChapterIII.RegularProjectionBound

/-! # ANNS III.2.96. Determinants of moving projections in coordinates on the exterior power. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}

abbrev Minor (p n : ℕ) := Index p n → ℂ

def minor (M : H p →L[ℂ] H n) : Minor p n :=
  fun I => (selector I * LinearMap.toMatrix' M.toLinearMap).det

def onMinors (L : H n →L[ℂ] H p) (v : Minor p n) : ℂ :=
  ∑ I, (LinearMap.toMatrix' L.toLinearMap * (selector I)ᵀ).det * v I

theorem minors_apply (L : H n →L[ℂ] H p) (M : H p →L[ℂ] H n) :
    onMinors L (minor M) = LinearMap.det (L.comp M).toLinearMap := by
  unfold onMinors minor
  rw [← cauchy_binet,← LinearMap.toMatrix'_comp,LinearMap.det_toMatrix']
  rfl

theorem minor_select (J : Index p n) (v : Minor p n) :
    onMinors (Matrix.toLin' (selector J)).toContinuousLinearMap v = v J := by
  unfold onMinors
  change (∑ I, (LinearMap.toMatrix' (Matrix.toLin' (selector J)) * (selector I)ᵀ).det * v I) = _
  simp only [LinearMap.toMatrix'_toLin',dual_selector,ite_mul,one_mul,zero_mul]
  simp

theorem matrix_entry (i : Fin p) (j : Fin n) :
    AnalyticAt ℂ (fun M : H n →L[ℂ] H p => LinearMap.toMatrix' M.toLinearMap i j) L := by
  exact ((ContinuousLinearMap.proj i : H p →L[ℂ] ℂ).comp
    (ContinuousLinearMap.apply ℂ (H p) (Pi.single j 1 : H n))).analyticAt _

theorem det_analytic {D : E → Matrix (Fin p) (Fin p) ℂ} {a : E}
    (hd : ∀ i j, AnalyticAt ℂ (fun z => D z i j) a) :
    AnalyticAt ℂ (fun z => (D z).det) a := by
  let G (σ : Equiv.Perm (Fin p)) (i : Fin p) (z : E) := D z (σ i) i
  let g (σ : Equiv.Perm (Fin p)) (z : E) :=
    (Equiv.Perm.sign σ : ℤ) * (∏ i, G σ i) z
  have he : (fun z => (D z).det) = ∑ σ, g σ := by
    ext z
    simp only [Finset.sum_apply,g,Finset.prod_apply,G,Matrix.det_apply']
  rw [he]
  exact Finset.analyticAt_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_prod _
    fun i _ => hd _ _)

theorem onMinors_analytic (v : Minor p n) (L : H n →L[ℂ] H p) :
    AnalyticAt ℂ (fun M => onMinors M v) L := by
  let D (I : Index p n) (M : H n →L[ℂ] H p) :=
    LinearMap.toMatrix' M.toLinearMap * (selector I)ᵀ
  let f (I : Index p n) (M : H n →L[ℂ] H p) := (D I M).det * v I
  rw [show (fun M => onMinors M v) = ∑ I, f I from
    funext fun M => (Finset.sum_apply M _ f).symm]
  apply Finset.analyticAt_sum
  intro I _
  apply AnalyticAt.mul _ analyticAt_const
  apply det_analytic
  intro i j
  let u (k : Fin n) (M : H n →L[ℂ] H p) :=
    LinearMap.toMatrix' M.toLinearMap i k * (selector I)ᵀ k j
  rw [show (fun M => D I M i j) = ∑ k, u k by
    funext M; simp only [Finset.sum_apply,D,Matrix.mul_apply,u]]
  exact Finset.analyticAt_sum _ fun k _ => (matrix_entry _ _).mul analyticAt_const

end ANNS.ChapterIII.RegularIntegration

