module

public import ANNS.ChapterI.DistributionCutoffs

/-! # The second-order distributional cutoff identity

The first derivatives fall on compactly supported localized functions:
Delta(a*u)=a*Delta(u)+2 sum_i D_i((D_i a)*u)-(Delta a)*u.
This form only loses one Sobolev order and requires no weak derivatives of u
as functions. It is the local bootstrap step for Laplace-type systems.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function TemperedDistribution LineDeriv
open scoped SchwartzMap Laplacian

namespace ANNS.DistributionCutoffs

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem lineDeriv_tsupport (v : E) (a : 𝓢(E,ℂ)) :
    tsupport (lineDerivOp v a : E → ℂ) ⊆ tsupport (a : E → ℂ) := by
  have he : (lineDerivOp v a : E → ℂ)=(fun x ↦ fderiv ℝ a x v) :=
    funext (fun _ ↦ SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _)
  rw [he]
  exact tsupport_fderiv_apply_subset ℝ v

theorem laplacian_tsupport (a : 𝓢(E,ℂ)) :
    tsupport ((Δ a : 𝓢(E,ℂ)) : E → ℂ) ⊆ tsupport (a : E → ℂ) := by
  rw [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E)]
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  simp only [sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact image_eq_zero_of_notMem_tsupport (fun h ↦ hn
    ((lineDeriv_tsupport _ _).trans (lineDeriv_tsupport _ _) h))

omit [FiniteDimensional ℝ E] in
theorem distribution_second_product (a : 𝓢(E,ℂ)) (u : 𝓢'(E,F)) (v : E) :
    lineDerivOp v (lineDerivOp v (smulLeftCLM F a u))=
      smulLeftCLM F a (lineDerivOp v (lineDerivOp v u))+
        (2 : ℂ) • lineDerivOp v (smulLeftCLM F (lineDerivOp v a) u)-
        smulLeftCLM F (lineDerivOp v (lineDerivOp v a)) u := by
  simp only [distribution_product_derivative,lineDerivOp_add]
  module

theorem distribution_laplacian_product (b : OrthonormalBasis ι ℝ E)
    (a : 𝓢(E,ℂ)) (u : 𝓢'(E,F)) :
    Δ (smulLeftCLM F a u)=smulLeftCLM F a (Δ u)+
      (2 : ℂ) • (∑ i,lineDerivOp (b i) (smulLeftCLM F (lineDerivOp (b i) a) u))-
      smulLeftCLM F (Δ a : 𝓢(E,ℂ)) u := by
  classical
  rw [TemperedDistribution.laplacian_eq_sum b,
    TemperedDistribution.laplacian_eq_sum b,SchwartzMap.laplacian_eq_sum b]
  simp only [distribution_second_product,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    map_sum,Finset.smul_sum]
  congr 1
  have hsum : smulLeftCLM F (∑ i,lineDerivOp (b i) (lineDerivOp (b i) a))=
      ∑ i,smulLeftCLM F (lineDerivOp (b i) (lineDerivOp (b i) a)) := by
    simpa only [← Finset.sum_apply] using smulLeftCLM_sum (F := F) (s := Finset.univ)
      (fun i _ ↦ (lineDerivOp (b i) (lineDerivOp (b i) a)).hasTemperateGrowth)
  have he : ((∑ i,lineDerivOp (b i) (lineDerivOp (b i) a) : 𝓢(E,ℂ)) : E → ℂ)=
      ∑ i,(lineDerivOp (b i) (lineDerivOp (b i) a) : E → ℂ) := by ext x; simp
  rw [he,hsum]
  simp

end ANNS.DistributionCutoffs
