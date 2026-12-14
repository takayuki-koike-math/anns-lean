module

public import ANNS.ChapterI.EllipticIntrinsicCommutator
public import ANNS.ChapterI.EllipticTestProduct

/-! # Real multiplication and the pointwise localization identity for operators of Laplace type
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

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
open scoped ComplexConjugate
variable {a b : M → ℝ} (ha : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) ∞ a)
    (hb : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) ∞ b)

theorem pointCut_left (u v : C.compatible) (x : M) :
    C.pointPair g (C.realCut ha u) v x = (a x : ℂ) * C.pointPair g u v x := by
  rw [pointPair,C.realCut_glue,(g.form x).smul_left,Complex.conj_ofReal]
  rfl

theorem pointCut_right (u v : C.compatible) (x : M) :
    C.pointPair g u (C.realCut ha v) x = (a x : ℂ) * C.pointPair g u v x := by
  rw [← C.pointPair_swap,C.pointCut_left,map_mul,Complex.conj_ofReal,C.pointPair_swap]

theorem pointCut_sq (u : C.compatible) (x : M) :
    (C.pointPair g (C.realCut ha u) (C.realCut ha u) x).re =
      (a x)^2 * g.metricNorm x (C.glue u x)^2 := by
  rw [C.pointCut_left,C.pointCut_right,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    C.pointPair_self,sq (a x),mul_assoc]

open scoped Bundle
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    (Q : C.DifferentialOperator 2)

def scalarDerivative (f : M → ℝ) (x : M) :
    TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ :=
  mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) f x

def LaplaceType : Prop :=
  ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ) (v : B x),
    C.realPrincipalSymbol Q x ξ v = ((-(‖ξ‖^2) : ℝ) : ℂ) • v

theorem localization_identity (hq : C.LaplaceType Q) (s : C.compatible)
    (hs : Q.map s = -s) (x : M) :
    2 * (C.pointPair g (Q.map (C.realCut ha s)) (C.realCut ha s) x).re +
      (C.pointPair g (C.realCut ha s) (C.realCut ha s) x).re =
    (C.pointPair g (Q.map (C.realCut ha (C.realCut ha s))) s x).re +
      2 * ‖scalarDerivative (n := n) a x‖^2 * g.metricNorm x (C.glue s x)^2 := by
  have h := C.double_commutator Q ha s x
  rw [hq,hs,sub_eq_add_neg] at h
  have hn : C.glue (-s) x = -C.glue s x := (C.globalEvaluation x).map_neg _
  rw [hn,smul_neg,← neg_smul,← neg_smul,smul_smul] at h
  have he := congrArg (fun v ↦ (g.form x).inner v (C.glue s x)) h
  simp only [(g.form x).add_left,(g.form x).smul_left,map_mul,map_neg,map_pow,
    Complex.conj_ofReal,map_ofNat] at he
  rw [show (2:ℂ) = ((2:ℝ) : ℂ) by norm_num] at he
  simp only [← Complex.ofReal_mul,← Complex.ofReal_neg,← Complex.ofReal_pow] at he
  have hr := congrArg Complex.re he
  simp only [Complex.add_re,Complex.re_ofReal_mul] at hr
  rw [C.pointCut_sq,C.pointCut_right,Complex.re_ofReal_mul,g.metricNorm_sq]
  unfold pointPair
  unfold scalarDerivative
  linear_combination -hr

end ANNS.SmoothBundle.CoordinateCover
