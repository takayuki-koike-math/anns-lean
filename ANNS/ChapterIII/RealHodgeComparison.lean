module

public import ANNS.ChapterIII.RealCoordinatePlane
public import ANNS.ChapterIII.EuclideanCounterexample
public import ANNS.ChapterI.EuclideanScalarHodgeLaplacian

/-! # ANNS III.2.76. The actual scalar Hodge Laplacian of I.8.59 and the complex trace formula of III.1.11 agree. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Metrics

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

open OneOne FubiniStudy

variable {n : ℕ}

open ANNS.EuclideanHodge

theorem direction_second {g : H n → ℂ} {x : RealModel n}
    (hg : ContDiffAt ℝ 2 g (join n x)) (v : RealModel n) :
    fderiv ℝ (fun y ↦ fderiv ℝ (g ∘ join n) y v) x v =
      second g (join n x) (join n v) (join n v) := by
  let L := (join n).toContinuousLinearMap
  have he : (fun y ↦ fderiv ℝ (g ∘ join n) y v) =ᶠ[𝓝 x]
      (fun z ↦ fderiv ℝ g z (join n v)) ∘ L := by
    filter_upwards [(join n).continuous.continuousAt.eventually (hg.eventually (by simp))]
      with y hy
    have e := ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
    exact congrArg (fun A : RealModel n →L[ℝ] ℂ ↦ A v) e
  rw [he.fderiv_eq,← second_eval hg]
  have hd := ((contDiff_direction hg (join n v)).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun A : RealModel n →L[ℝ] ℂ ↦ A v) (hd.comp x L.hasFDerivAt).fderiv

theorem hodge_trace {g : H n → ℂ} {x : RealModel n}
    (hg : ContDiffAt ℝ 2 g (join n x)) :
    scalarHodgeLaplacian (n+n) (g ∘ join n) x = annsLaplacian g (join n x) := by
  have hc := hg.comp x ((join n).contDiff.contDiffAt (n := 2))
  rw [miniExercise_I_8_59 _ _ hc,Fin.sum_univ_add,← Finset.sum_add_distrib,
    formula_36 hg,Matrix.trace,neg_mul,Finset.mul_sum]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [direction_second hg,direction_second hg,real_basis,imag_basis,Matrix.diag_apply]
  change _ = 4 * levi g (join n x) (e i) (e i)
  rw [levi_diag hg]
  ring

theorem hodge_harmonic (x : RealModel 2) :
    scalarHodgeLaplacian 4 (h ∘ join 2) x = 0 :=
  (hodge_trace (h_smooth.contDiffAt.of_le (by simp))).trans (harmonic _)

theorem linear_formula (x : RealModel 2) : u (join 2 x) = (x 0 : ℂ) := by
  rw [u,join_apply]
  simp

end ANNS.ChapterIII.Pluriharmonic.Metrics
